import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s29912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 7969714098252183502870) (lf 90117)) (node (lf 7046897705) (lf 136347495743516) (lf 1153025970560024632) (lf 7046897705)) (node (lf 14698504331) (lf 1144039658134224996) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 747674510265991180) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1384593) (lf 1105950) (lf 140747555454998) (lf 1384593)) (node (lf 61026184060967) (lf 117659287601196) (lf 108857825820742) (lf 61026184060967)) (node (lf 16443449493) (lf 137998776385558) (lf 16443449493) (lf 16443449493)) (node (lf 17114783959) (lf 8559955861018387841038) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 12483338298) (lf 747685505382268960) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 13690830902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451407) (lf 1044959919931719728) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358969585) (lf 1153024868229808142) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 33537050976269) (lf 1144039658604183652) (lf 8560181053094384680996) (lf 33537050976269)) (node (lf 69823216607263) (lf 138553766936676) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007725) (lf 639588118269378572) (lf 1007725) (lf 1007725)) (node (lf 3473717) (lf 8560036929110215540756) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138823) (lf 3539315) (lf 6789194535126662774806) (lf 1138823)) (node (lf 11745468587) (lf 6845546526) (lf 140749837156408) (lf 11745468587)) (node (lf 130305886822541) (lf 124803965648908) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 7969822179145682452492) (lf 974947) (lf 974947))) (node (node (lf 13624369291) (lf 1026915281966759980) (lf 828759098794639408) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 1135002771930923054) (lf 118753564786776) (lf 8781442908838841073806)) (node (lf 103367511432038389123694614) (lf 124809066528856) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956054201) (lf 720660612304338958) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182728842672787832836) (lf 835591) (lf 8560118000500578123808) (lf 10182728842672787832836)) (node (lf 136351858360472) (lf 1144052852273938486) (lf 136351858360472) (lf 136351858360472)) (node (lf 827491) (lf 124807186874428) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 972855591146553358) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613844549654) (lf 136347495153692) (lf 855775194974240806) (lf 10551960982613844549654)) (node (lf 11953940559313576148996) (lf 8855365009061525962828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958091) (lf 7969660049559096819724) (lf 1958091) (lf 1958091)) (node (lf 3350935) (lf 1153022669609173012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3359103) (lf 8560117995003019984918) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 16912449566) (lf 140750105477180) (lf 90673421238059478307651620)) (node (lf 131405532684431) (lf 1044959917650018318) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056419) (lf 855760901323079692) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 1080959577006932014) (lf 103364428546108) (lf 1171471)) (node (lf 132503030833321) (lf 9372080992216517935150) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900403601495359512) (lf 124805307924512) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 720654011073822734) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 927853682484691020) (lf 891800693324169248) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 9298276008120105762874) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229092) (lf 124807857963078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 675621314140225556) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1135009369000722460) (lf 8560136023695180660784) (lf 1351717)) (node (lf 963880284776317062) (lf 963883576800755790) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 675616916227932172) (lf 7315497005) (lf 7315497005)) (node (lf 3178833) (lf 8560172037099036901396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 204817) (lf 1089564) (lf 882787996645490710) (lf 204817)) (node (lf 103915460010125) (lf 1144031961552699422) (lf 140750239793214) (lf 103915460010125)) (node (lf 1728595) (lf 1044959918052671508) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 76972122931212) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731791) (lf 1089590) (lf 118757591335000) (lf 2214731791)) (node (lf 33538930286629) (lf 1080976068271767604) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696389844770185298) (lf 1022421580158320678) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14093884496544902529086) (lf 792711606051405838) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 1117005966212005966) (lf 1153012775078117412) (lf 12416458905)) (node (lf 139100906021037) (lf 119861129461846) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454227529) (lf 140754334449752) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 6936696429023057936404) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 113256543404060) (lf 96763332231216) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 9372081009808703979598) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 7010483400919983849484) (lf 8523735143) (lf 8523735143)) (node (lf 3391835) (lf 738675011350724630) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3391851) (lf 1153009475603660822) (lf 155655)) (node (lf 15637749927) (lf 11543085086) (lf 7969885253729721565240) (lf 15637749927)) (node (lf 44535388921869) (lf 9372063007504822370404) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419347121) (lf 7010555458514021908492) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1646761) (lf 125353386082334) (lf 846764701211131936) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 136350985551916) (lf 8560262136579375169606) (lf 91277957943849737030778894)) (node (lf 134154915823764) (lf 137999447965728) (lf 134154915823764) (lf 134154915823764)) (node (lf 13872496543863466164312) (lf 6051207674188580175886) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 13825064965) (lf 7010555469509138186272) (lf 12013707411)) (node (lf 66524279136309) (lf 15301640246) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641437727) (lf 1130506872911527992) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249050865) (lf 7305793436785970806798) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164998020239958028) (lf 136348368306278) (lf 6789194543922755797030) (lf 10478164998020239958028)) (node (lf 139650796044462) (lf 16912449638) (lf 139650796044462) (lf 139650796044462)) (node (lf 909387) (lf 1152999579327774732) (lf 909387) (lf 909387)) (node (lf 3473719) (lf 792714903646765076) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3424633) (lf 792716003158392854) (lf 1335435)) (node (lf 12550791339) (lf 981886979388424222) (lf 855787289602146364) (lf 12550791339)) (node (lf 1062962225558880396) (lf 140752723214348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1153022669072302092) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 1080958476085460999) (lf 96767358763056) (lf 42334217805837)) (node (lf 62125695688749) (lf 117659421818926) (lf 140753058463836) (lf 62125695688749)) (node (lf 118211661586583) (lf 16845586526) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 855768601125699598) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 83572884127876) (lf 16107044871) (lf 846764697184600096) (lf 83572884127876)) (node (lf 11585104751533025091634) (lf 119859250413626) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1859747) (lf 1022424880303865918) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 140747018567694) (lf 3162383) (lf 3162383))) (node (node (lf 10625473221738958618640) (lf 927837185984806940) (lf 140748629196838) (lf 10625473221738958618640)) (node (lf 13758963909) (lf 8855401037858544992332) (lf 13758963909) (lf 13758963909)) (node (lf 2056395) (lf 1153002877862707212) (lf 2056395) (lf 2056395)) (node (lf 3227973) (lf 846758099980615700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3473791) (lf 7305757412386998288406) (lf 188423)) (node (lf 97318390292645) (lf 1080976068271767582) (lf 103360401997884) (lf 97318390292645)) (node (lf 130855776895118) (lf 124804905730068) (lf 130855776895118) (lf 130855776895118)) (node (lf 1728691) (lf 882782498953134092) (lf 1728691) (lf 1728691))) (node (node (lf 81605370651179753903570950) (lf 3624304647) (lf 104463940173886) (lf 81605370651179753903570950)) (node (lf 8855234388183685070992) (lf 1080966172666970164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711885015) (lf 140754333990944) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050138345532) (lf 1153009475066789902) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825410069) (lf 1026932871938015239) (lf 87967239110688) (lf 3825410069)) (node (lf 1548349) (lf 13691043916) (lf 1548349) (lf 1548349)) (node (lf 57731273252903) (lf 1044959921408114758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473695) (lf 720660612706992148) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 14630469660) (lf 855780692532379696) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 9371909873022863589454) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 828747003227209740) (lf 16175177901) (lf 16175177901)) (node (lf 3293521) (lf 81370035126292) (lf 3293521) (lf 3293521)))) (node (node (node (lf 598057) (lf 113258623778844) (lf 891795195900248086) (lf 598057)) (node (lf 6936768500368374268044) (lf 1144034160575987742) (lf 891820484667686980) (lf 6936768500368374268044)) (node (lf 1728707) (lf 137999045279766) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 1153049057351761932) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 113258623778870) (lf 17181130844) (lf 3288473613)) (node (lf 33538661720085) (lf 1080981565829988404) (lf 33538661720085) (lf 33538661720085)) (node (lf 137453652033738) (lf 124805710479398) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304358953199) (lf 7010591488410552565774) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 120409073868939) (lf 1080981567239487574) (lf 792723700679311396) (lf 120409073868939)) (node (lf 138551150198956) (lf 136353804124246) (lf 138551150198956) (lf 138551150198956)) (node (lf 108807751488355205487591464) (lf 17181925468) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309863) (lf 720657310414012436) (lf 3309863) (lf 3309863))) (node (node (lf 95668787273862) (lf 981902372551442460) (lf 140749300285488) (lf 95668787273862)) (node (lf 1663051) (lf 9371927891819419615318) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 720652912501719052) (lf 8523735087) (lf 8523735087)) (node (lf 3539291) (lf 855768601662570518) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 738672808435154966) (lf 286731)) (node (lf 12416589993) (lf 1116988373152940062) (lf 101161378644024) (lf 12416589993)) (node (lf 44535388872717) (lf 1144050653250650214) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 792710506405560332) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9597722763) (lf 94566925893676) (lf 87971265757216) (lf 9597722763)) (node (lf 97318524477583) (lf 7896134299634698403884) (lf 118753564754000) (lf 97318524477583)) (node (lf 1761367) (lf 124806919045176) (lf 1761367) (lf 1761367)) (node (lf 141303956300009) (lf 7010438366023221690382) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161207443) (lf 14630469637) (lf 792721501521838112) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 16912449590) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12913288357382309134366) (lf 124806918438968) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3514795) (lf 891790797719519246) (lf 3514795) (lf 3514795))) (node (node (lf 52229017165847) (lf 1135043454465704056) (lf 7010591501604692099110) (lf 52229017165847)) (node (lf 13356277955) (lf 139654083887216) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 6051198665889813790732) (lf 614443) (lf 614443)) (node (lf 3309881) (lf 1153018271562596372) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1153018271696814102) (lf 1597603)) (node (lf 1417261) (lf 13690830878) (lf 891816085681651772) (lf 1417261)) (node (lf 52232238784583) (lf 124804905680910) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056437) (lf 7969840193544191967244) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017453136398098436) (lf 1135001672419213319) (lf 855785094605422648) (lf 81000834017453136398098436)) (node (lf 91882494582086001678942224) (lf 136351119769646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108004270019068054) (lf 1022413883174158368) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1024123) (lf 84671925567502) (lf 1024123) (lf 1024123))) (node (node (lf 84023517438318590189256710) (lf 16912449541) (lf 855771896305139744) (lf 84023517438318590189256710)) (node (lf 105016045559987) (lf 136351925076026) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293455) (lf 693636815919431700) (lf 3293455) (lf 3293455))) (node (node (lf 10805772432) (lf 125351036878876) (lf 828759094633889840) (lf 10805772432)) (node (lf 1630279) (lf 8855464088253328293964) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 6493929530858903093260) (lf 8389533805) (lf 8389533805)) (node (lf 3227975) (lf 855765298430066708) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 8925724700) (lf 846759199626461206) (lf 1237127)) (node (lf 95119232770189) (lf 963883575726948382) (lf 140750105591868) (lf 95119232770189)) (node (lf 62127843434573) (lf 1022413882368851988) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131109) (lf 891789698207891468) (lf 8121131109) (lf 8121131109))) (node (node (lf 113811198697611) (lf 112159112134708) (lf 1044942876025094212) (lf 113811198697611)) (node (lf 3691421747) (lf 14362001460) (lf 3691421747) (lf 3691421747)) (node (lf 2040025) (lf 1022424878559035428) (lf 2040025) (lf 2040025)) (node (lf 1153060609606975724) (lf 7305658328797149446158) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5973155865) (lf 1080976068271767559) (lf 1044923081460252704) (lf 5973155865)) (node (lf 33539064438813) (lf 117661569302606) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908841) (lf 15234482256) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 84672328106004) (lf 3211553) (lf 3211553))) (node (node (lf 125905692598437) (lf 16643981340) (lf 8560172052492199690288) (lf 125905692598437)) (node (lf 5436416069) (lf 9371927887421373104206) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 84671791235084) (lf 16980484301) (lf 16980484301)) (node (lf 3473751) (lf 972858889547218964) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253511) (lf 125353251864604) (lf 82469680971798) (lf 1253511)) (node (lf 8707709974640019669132) (lf 1135039055815114782) (lf 1044942872669454404) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1022420479572934678) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 6493920524759159963662) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 119855693643830) (lf 6125057710773940551712) (lf 5436219409)) (node (lf 34638441930791) (lf 1117018059967332404) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020317460381850) (lf 140754334040102) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118619886) (lf 828740403070435342) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 119859250946186) (lf 1080983766262743130) (lf 828752496758816804) (lf 119859250946186)) (node (lf 34638576148511) (lf 14630568026) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117024664621449416) (lf 5460875833932270125068) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457327) (lf 6493992585651732906004) (lf 3457327) (lf 3457327))) (node (node (lf 3288670247) (lf 1117010363385823260) (lf 846777891189915704) (lf 3288670247)) (node (lf 13893214411) (lf 9372062999808240975958) (lf 13893214411) (lf 13893214411)) (node (lf 16175194287) (lf 6789140486433576091660) (lf 16175194287) (lf 16175194287)) (node (lf 3375461) (lf 84672462438422) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 747680006884605974) (lf 1138821)) (node (lf 1400875) (lf 139646432870430) (lf 101161378742328) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 124804905664524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974965) (lf 6936804511016068513804) (lf 974965) (lf 974965))) (node (node (lf 10403045515) (lf 918828890909671468) (lf 90170289012772) (lf 10403045515)) (node (lf 105015105872015) (lf 1080958476085936172) (lf 17180622928) (lf 105015105872015)) (node (lf 48934106488855) (lf 138001461231678) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283625) (lf 675618015605342222) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 15301910628) (lf 7010591498306157215776) (lf 1220629)) (node (lf 12416516248) (lf 963883575726948406) (lf 12416516248) (lf 12416516248)) (node (lf 17181638816) (lf 1044959920468590648) (lf 17181638816) (lf 17181638816)) (node (lf 3227913) (lf 78071500242958) (lf 3227913) (lf 3227913))) (node (node (lf 34636696838159) (lf 113254932398108) (lf 1153022670817132582) (lf 34636696838159)) (node (lf 14161633475) (lf 7896134317226884448332) (lf 14161633475) (lf 14161633475)) (node (lf 1941707) (lf 7010429357724455305228) (lf 1941707) (lf 1941707)) (node (lf 3473723) (lf 7969822183543728963604) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3441021) (lf 828744800177422358) (lf 172037)) (node (lf 33538393350157) (lf 15301640222) (lf 1153030368875036732) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 78071970005006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056439) (lf 1153024868095590412) (lf 2056439) (lf 2056439))) (node (node (lf 774698310208405636) (lf 918829990421299246) (lf 101165405290552) (lf 774698310208405636)) (node (lf 97318524526761) (lf 8855364992568851546158) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 1022424878290599968) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 6789122473134578204686) (lf 2072827) (lf 2072827))) (node (node (lf 117657945956486) (lf 17046741118) (lf 7305793446681575456800) (lf 117657945956486)) (node (lf 105015911276715) (lf 8855401027962940342330) (lf 105015911276715) (lf 105015911276715)) (node (lf 130307766132901) (lf 124807723860036) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 6936651393026784149524) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 125351036895260) (lf 846773492338098224) (lf 12013838499)) (node (lf 118211393167559) (lf 9372026965513663807564) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693645) (lf 7305586270103599759372) (lf 7315693645) (lf 7315693645)) (node (lf 3457357) (lf 8560145015501272629268) (lf 3457357) (lf 3457357)))) (node (node (node (lf 139271) (lf 8925904924) (lf 855766398747000854) (lf 139271)) (node (lf 130304007577765) (lf 981902372551442462) (lf 1044939574134571070) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 1022424877485293588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 140746884251660) (lf 7852564533) (lf 7852564533))) (node (node (lf 927837190414786694) (lf 136348368306228) (lf 10335518800) (lf 927837190414786694)) (node (lf 12550824099) (lf 16107044916) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 124805576376356) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 1153012773601722382) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563877015) (lf 963883578881130574) (lf 1153049058693939232) (lf 14563877015)) (node (lf 68723570810925) (lf 131955220676686) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642343) (lf 124809066020952) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 1044919785878257684) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284114751620) (lf 1117004865827602460) (lf 1044931877553176624) (lf 1026915284114751620)) (node (lf 7047094345) (lf 1080977167783608398) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 140747824267276) (lf 7584211047) (lf 7584211047)) (node (lf 3277145) (lf 140747421220884) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253509) (lf 138547391594524) (lf 82469681070102) (lf 1253509)) (node (lf 34637904994347) (lf 11543150636) (lf 140750642446404) (lf 34637904994347)) (node (lf 14564352149) (lf 1022435872735952918) (lf 14564352149) (lf 14564352149)) (node (lf 7986798647) (lf 7231790287708884205582) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 9060532278) (lf 8560027928508030550048) (lf 10805715085)) (node (lf 34638307581975) (lf 1135039055815114804) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718491165) (lf 1022424879364341808) (lf 68725718491165) (lf 68725718491165)) (node (lf 1148555360443678910) (lf 846754800640425998) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 51129505521685) (lf 1080989262411497479) (lf 1153024869706203172) (lf 51129505521685)) (node (lf 69823216705567) (lf 139652607492186) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117024664621220008) (lf 6493893502061884063756) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309873) (lf 8560027921910960783380) (lf 3309873) (lf 3309873))) (node (node (lf 3825541157) (lf 125351171489820) (lf 855785089639366712) (lf 3825541157)) (node (lf 13893198019) (lf 9372063002007264231514) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 7969732107153134878732) (lf 1974385) (lf 1974385)) (node (lf 3506533) (lf 6789122477532624715798) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 720658409925640214) (lf 155653)) (node (lf 11342766245) (lf 1117024657037197340) (lf 882806687403638840) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 9298240002412830916708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192074417) (lf 8560036924712169029644) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1646737) (lf 113258757996574) (lf 1153049058022850582) (lf 1646737)) (node (lf 34637904994319) (lf 119858310889516) (lf 1044943972181082182) (lf 34637904994319)) (node (lf 16443285653) (lf 1044959918186889238) (lf 16443285653) (lf 16443285653)) (node (lf 139654621749462) (lf 1153002877996924942) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 1543675923) (lf 13690830853) (lf 8560036935707285307424) (lf 1543675923)) (node (lf 1515577) (lf 13825065014) (lf 1515577) (lf 1515577)) (node (lf 52232909873183) (lf 140752723509296) (lf 52232909873183) (lf 52232909873183)) (node (lf 17249067257) (lf 855762000700489742) (lf 17249067257) (lf 17249067257))) (node (node (lf 51129237020685) (lf 1144039658738401380) (lf 1044925280483409956) (lf 51129237020685)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (node (lf 893003) (lf 7969633027961332547596) (lf 893003) (lf 893003)) (node (lf 3522869) (lf 6789194534027151147028) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204359) (lf 3252619) (lf 6936768487716607623190) (lf 1204359)) (node (lf 11611234467) (lf 138546787041310) (lf 1153049060304551992) (lf 11611234467)) (node (lf 129756131049668) (lf 1022435872064864268) (lf 129756131049668) (lf 129756131049668)) (node (lf 974931) (lf 828739303424589836) (lf 974931) (lf 974931))) (node (node (lf 7453250302387237781643) (lf 94566926303276) (lf 846773497304154160) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 102266258800686) (lf 1044953867785830488) (lf 8781505959783715651726)) (node (lf 135804250415303) (lf 15234973788) (lf 135804250415303) (lf 135804250415303)) (node (lf 136904835801273) (lf 792718206342397966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836929063844724740) (lf 1106022) (lf 7010609512704666730528) (lf 10182836929063844724740)) (node (lf 136351858360472) (lf 112162668904506) (lf 136351858360472) (lf 136351858360472)) (node (lf 843875) (lf 124807186972732) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1153040261392826382) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550765582) (lf 11543085084) (lf 1153025969352065062) (lf 86441664369572614550765582)) (node (lf 11953940561512800755716) (lf 9150512914241415659596) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958059) (lf 666609716838957068) (lf 1958059) (lf 1958059)) (node (lf 3547567) (lf 7010609506107596963860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1153022669743390742) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 17046683678) (lf 972880879779774524) (lf 90673421238059478307651596)) (node (lf 130855776895174) (lf 140752723230734) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056403) (lf 1153025967607234572) (lf 2056403) (lf 2056403))) (node (node (lf 43432789811215) (lf 1116988374025961518) (lf 1044938477978583100) (lf 43432789811215)) (node (lf 132503030833297) (lf 102258474139700) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549304248486395928) (lf 124805307940896) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 68727329235005) (lf 720654011879129102) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410071) (lf 963882479369502796) (lf 891800693458386976) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 113263388508236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8707908163813707907236) (lf 1022435875957178438) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 675621314274443284) (lf 3227927) (lf 3227927))) (node (node (lf 55528894308389) (lf 13690830876) (lf 1153024870511509552) (lf 55528894308389)) (node (lf 963883583378350214) (lf 8855401038958056620110) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175177957) (lf 8559964867118130970636) (lf 16175177957) (lf 16175177957)) (node (lf 3211601) (lf 891794096254402580) (lf 3211601) (lf 3211601)))) (node (node (node (lf 335889) (lf 229383) (lf 891795194960723990) (lf 335889)) (node (lf 130304812884133) (lf 1080983764853276702) (lf 1044939574134685758) (lf 130304812884133)) (node (lf 6107619411) (lf 140752723279892) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 1044912086343974924) (lf 2072821) (lf 2072821))) (node (node (lf 3288473615) (lf 442375) (lf 140751985131608) (lf 3288473615)) (node (lf 33538930286613) (lf 113256543404084) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696389844770185290) (lf 1022424878693253158) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 14093884496544902398014) (lf 8560081961807954444302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942553) (lf 1144027564110495822) (lf 6789194542823244169252) (lf 14563942553)) (node (lf 12685099180) (lf 125358687682646) (lf 12685099180) (lf 12685099180)) (node (lf 62129454227497) (lf 15234482268) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407))) (node (node (lf 783718705347707014) (lf 1080977167783411740) (lf 1044931877553274928) (lf 783718705347707014)) (node (lf 14564270277) (lf 8855419057754612645974) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 7305631306099873546252) (lf 7449927759) (lf 7449927759)) (node (lf 3440987) (lf 792718206879268886) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286727) (lf 3457387) (lf 6789140491931134230550) (lf 286727)) (node (lf 11879653541) (lf 11677319198) (lf 891813887597920312) (lf 11879653541)) (node (lf 42336231399437) (lf 1135039055815114854) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 7231916387398939181068) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7379454317793767374980) (lf 9060532254) (lf 855771900465889312) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 138550008840236) (lf 108857960136774) (lf 105015240155307)) (node (lf 1098997070428668052) (lf 124805576867876) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496543863466164280) (lf 6493929531958414721038) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161191059) (lf 13825515598) (lf 7231916398394055458848) (lf 14161191059)) (node (lf 66524279136297) (lf 835638) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364418591) (lf 1022421581366280248) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249018097) (lf 882783597659455502) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736230924) (lf 138547391594598) (lf 6936768496512700645414) (lf 85837127663781805736230924)) (node (lf 17047216302) (lf 17046683750) (lf 17047216302) (lf 17047216302)) (node (lf 909355) (lf 5534689831825006821388) (lf 909355) (lf 909355)) (node (lf 3178809) (lf 7969786154746709934100) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3449251) (lf 792716003963699222) (lf 1597579)) (node (lf 11745452171) (lf 1080966172666970142) (lf 1153025970828460092) (lf 11745452171)) (node (lf 129756131000460) (lf 140754333827084) (lf 129756131000460) (lf 129756131000460)) (node (lf 679987) (lf 7010609501709550452748) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 1116987274514333740) (lf 96767358779440) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 119858445107246) (lf 140753058463838) (lf 62125695688745)) (node (lf 135804116066455) (lf 127558583795816) (lf 135804116066455) (lf 135804116066455)) (node (lf 9187586568371679461560) (lf 84671925452814) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237015) (lf 16643981317) (lf 8560136014899087638560) (lf 1237015)) (node (lf 11585104751533025091626) (lf 125356808634426) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1876069) (lf 124807321092158) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 1044913185855619086) (lf 3211535) (lf 3211535))) (node (node (lf 10625473221738958618640) (lf 3624304668) (lf 6936804530807277813808) (lf 10625473221738958618640)) (node (lf 15369576645) (lf 8412697194487219961932) (lf 15369576645) (lf 15369576645)) (node (lf 1663147) (lf 693636815382560780) (lf 1663147) (lf 1663147)) (node (lf 3260741) (lf 846758100114833428) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 3506559) (lf 846759198686937110) (lf 319495)) (node (lf 103915728511147) (lf 1117004865827602462) (lf 1044938474623041596) (lf 103915728511147)) (node (lf 130855776862350) (lf 1022405086275698708) (lf 130855776862350) (lf 130855776862350)) (node (lf 9224480056518695862450) (lf 882782499087351820) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723237347941498886) (lf 425989) (lf 140750240301118) (lf 81605370723237347941498886)) (node (lf 1080961229026328720) (lf 1144016568389681204) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384921) (lf 1022418281489170468) (lf 14564384921) (lf 14564384921)) (node (lf 114852565098911132447113276) (lf 8560027918612425900046) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972893717) (lf 1026932874287022156) (lf 1044923081460154400) (lf 5972893717)) (node (lf 33539064504365) (lf 131955086458956) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798918) (lf 140752723689542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 792718206745051156) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 15301640220) (lf 8560145030894435418160) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 8855419053356566134862) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 846761401736724492) (lf 16980484325) (lf 16980484325)) (node (lf 3342673) (lf 81370169344020) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 8560181045397803286550) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 131948912361502) (lf 8560181070686570725444) (lf 8707709976289488486564)) (node (lf 1728659) (lf 1022405086409916438) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 5534689832924518449166) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 113258757996598) (lf 127553684439134) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 1080983764853276724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 137453652033690) (lf 1022435873809694758) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304358953151) (lf 7305739393590442262542) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 102264984453258) (lf 1117010364258517078) (lf 8560081973902582349860) (lf 102264984453258)) (node (lf 16912982188) (lf 138552827412566) (lf 16912982188) (lf 16912982188)) (node (lf 136905372803301) (lf 127558583386206) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375405) (lf 720657310548230164) (lf 3375405) (lf 3375405))) (node (node (lf 95668720124038) (lf 1026938369496236060) (lf 7010609525898806263864) (lf 95668720124038)) (node (lf 5302231115) (lf 1080981565830119510) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 8560009903114404757516) (lf 7449731119) (lf 7449731119)) (node (lf 3162463) (lf 84672462323734) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 738672808569372694) (lf 548875)) (node (lf 15637815465) (lf 102258474123294) (lf 1044936275599687736) (lf 15637815465)) (node (lf 51132727140365) (lf 9298276037806919712880) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153054011731837104) (lf 792710506539778060) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403029131) (lf 94566925910060) (lf 1044923084815794208) (lf 10403029131)) (node (lf 105015240155279) (lf 8855364991469339918380) (lf 1044953867785797712) (lf 105015240155279)) (node (lf 48934106587159) (lf 124807187480636) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956299993) (lf 7305586271203111387150) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013756563) (lf 14630821978) (lf 792721501656055840) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 17046683702) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17248755873) (lf 101161714286648) (lf 17248755873) (lf 17248755873)) (node (lf 3383707) (lf 891790797853736974) (lf 3383707) (lf 3383707))) (node (node (lf 34636831121423) (lf 1144050653720461432) (lf 7231952430489609371686) (lf 34636831121423)) (node (lf 13624713411) (lf 138555109113976) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133264657432618) (lf 6493920523659648335884) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359035) (lf 6936804515414115024916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 6936804516513626652694) (lf 7158066364012550996100)) (node (lf 33538124898317) (lf 13825064990) (lf 7969885255928744820796) (lf 33538124898317)) (node (lf 44535523106831) (lf 137999045214222) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 846753701934104588) (lf 2007267) (lf 2007267))) (node (node (lf 95117487743115) (lf 1144008871808172039) (lf 101165405175864) (lf 95117487743115)) (node (lf 11216124826914795126800) (lf 138550143057966) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076770979996205891734) (lf 1022418281220735008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 1044919785475604494) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 16912523388) (lf 855771896439357472) (lf 84023517546404981246148614)) (node (lf 105016045559963) (lf 138550948364346) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598382910851810972958756) (lf 124807723745348) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178773) (lf 5903633724897170210836) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 6845530140) (lf 8560118009296671146032) (lf 2617548835)) (node (lf 56630687948871) (lf 9150611993433217990732) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 6789077436038792790028) (lf 7584194637) (lf 7584194637)) (node (lf 3260743) (lf 7969849205141493235732) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 94566925828124) (lf 8560136009401529499670) (lf 1368199)) (node (lf 103915460059277) (lf 1080977167783411742) (lf 1153049060572987452) (lf 103915460059277)) (node (lf 44535523155985) (lf 1022418280415428628) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121131061) (lf 76971988615180) (lf 8121131061) (lf 8121131061))) (node (node (lf 783705509597364358) (lf 113258757996596) (lf 108861986668614) (lf 783705509597364358)) (node (lf 3959857203) (lf 14630469684) (lf 3959857203) (lf 3959857203)) (node (lf 1777817) (lf 1022425978070679588) (lf 1777817) (lf 1777817)) (node (lf 9445872513900345131196) (lf 747675608838094862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893333) (lf 1117004866700378188) (lf 140748226527264) (lf 10268893333)) (node (lf 68723570860077) (lf 119860592590926) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243941) (lf 127558583386192) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 972862191840198676) (lf 3244321) (lf 3244321))) (node (node (lf 774711505958748292) (lf 16912449564) (lf 1153029268558086192) (lf 774711505958748292)) (node (lf 5973286981) (lf 1026933971584057422) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 972862191303327756) (lf 16980484269) (lf 16980484269)) (node (lf 3178841) (lf 972858889681436692) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384583) (lf 131950321729564) (lf 1044917583902015510) (lf 1384583)) (node (lf 8707709976289488437388) (lf 1144046255204073502) (lf 140750642348100) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1022424877619511318) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 6789068429939049660430) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956877) (lf 119855827861558) (lf 6493992592248802672672) (lf 9731956877)) (node (lf 34638441930775) (lf 131948912361524) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725718605901) (lf 1022418282294476848) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099734106302) (lf 8560117990604973473806) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981886983751221386) (lf 1117012563281772634) (lf 8560118002699601379364) (lf 981886983751221386)) (node (lf 69823216705591) (lf 131956025983066) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117024664621449384) (lf 5534662810227242549260) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178801) (lf 6789140490831622602772) (lf 3178801) (lf 3178801))) (node (node (lf 3825541159) (lf 1144031961552699420) (lf 846777891324133432) (lf 3825541159)) (node (lf 13758980291) (lf 9372081014206750490710) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 6936714439023520940044) (lf 17114718415) (lf 17114718415)) (node (lf 3391845) (lf 1044919786012475414) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 747680007689912342) (lf 1204357)) (node (lf 3154485291) (lf 442398) (lf 1044936275599786040) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1022405085738827788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958563) (lf 7010591487311040937996) (lf 958563) (lf 958563))) (node (node (lf 11476787339) (lf 918828887084204039) (lf 91269800624166) (lf 11476787339)) (node (lf 131403384938639) (lf 9298239971626505338924) (lf 127550328914000) (lf 131403384938639)) (node (lf 52232641372183) (lf 124807724351556) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956283577) (lf 675618015739559950) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004465171) (lf 15301640199) (lf 828750297735561248) (lf 29139004465171)) (node (lf 16644513960) (lf 1135026961187029046) (lf 16644513960) (lf 16644513960)) (node (lf 2097312) (lf 140752723574840) (lf 2097312) (lf 2097312)) (node (lf 3260681) (lf 78071634460686) (lf 3260681) (lf 3260681))) (node (node (lf 52228882882575) (lf 117653515780124) (lf 846767994779959334) (lf 52228882882575)) (node (lf 1613893) (lf 8043708269816829296716) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 7231790286609372577804) (lf 1941675) (lf 1941675)) (node (lf 3506491) (lf 828743701471100948) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3473789) (lf 7969822184643240591382) (lf 303109)) (node (lf 33538124849165) (lf 835614) (lf 103360267681852) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 124804099866638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 855760900383555596) (lf 2023651) (lf 2023651))) (node (node (lf 918813498284261508) (lf 963865986695086126) (lf 140749837647928) (lf 918813498284261508)) (node (lf 132503030849709) (lf 8855401021365870575662) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882073) (lf 1022425977802244128) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089211) (lf 6936696425724523053070) (lf 2089211) (lf 2089211))) (node (node (lf 117657878806662) (lf 17046683655) (lf 882793493264105504) (lf 117657878806662)) (node (lf 105015911276699) (lf 9150566947541339553850) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705812644005) (lf 1044959921273897028) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293461) (lf 7010438369321756573716) (lf 3293461) (lf 3293461))) (node (node (lf 11476983971) (lf 131948911968284) (lf 7969840213335401267248) (lf 11476983971)) (node (lf 118211393151171) (lf 9372081008709192351820) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693613) (lf 675616915288408076) (lf 7315693613) (lf 7315693613)) (node (lf 3490125) (lf 1153025968144105492) (lf 3490125) (lf 3490125)))) (node (node (node (lf 204807) (lf 3489890311) (lf 855766398881218582) (lf 204807)) (node (lf 103915728511117) (lf 1080981565829988382) (lf 972881979291402302) (lf 103915728511117)) (node (lf 101553901283135817486237712) (lf 1022425976996937748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980582645) (lf 972854491500707852) (lf 16980582645) (lf 16980582645))) (node (node (lf 927837190347636870) (lf 136347495333895) (lf 10335535184) (lf 927837190347636870)) (node (lf 12550824083) (lf 16643981364) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189267) (lf 140752723410980) (lf 52233044189267) (lf 52233044189267)) (node (lf 2089087) (lf 6936768483318561112078) (lf 2089087) (lf 2089087))) (node (node (lf 10805780629) (lf 963883579015348302) (lf 6789149506826970382372) (lf 10805780629)) (node (lf 68723570810909) (lf 136353267253326) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129454243913) (lf 124809066037336) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 140747824332820) (lf 3195173) (lf 3195173))) (node (node (lf 1026915284316102788) (lf 1135019264605519900) (lf 140749300170800) (lf 1026915284316102788)) (node (lf 7047159881) (lf 9298239990318203011150) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535)) (node (lf 3293529) (lf 1044916484390502420) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1384581) (lf 245765) (lf 1044917583902113814) (lf 1384581)) (node (lf 26941189349391) (lf 1080958476085526572) (lf 140750642462788) (lf 26941189349391)) (node (lf 14161584277) (lf 124804636835862) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 666610815545278478) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 136348368306230) (lf 6494001599448057430048) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 12482723894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909938767) (lf 1022425978875985968) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304359002361) (lf 846754801445732366) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 33537319477261) (lf 1117018060839911524) (lf 1153025969217847332) (lf 33537319477261)) (node (lf 34638307647519) (lf 15301656676) (lf 34638307647519) (lf 34638307647519)) (node (lf 9150666052578913616040) (lf 6789041407241773760524) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375413) (lf 6494001592850987663380) (lf 3375413) (lf 3375413))) (node (node (lf 7046766629) (lf 1080989262411497500) (lf 7969849224932702535736) (lf 7046766629)) (node (lf 14698537163) (lf 9372081016405773746266) (lf 14698537163) (lf 14698537163)) (node (lf 62129454063665) (lf 738667311011233804) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539301) (lf 6936696430122569564182) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 720658410059857942) (lf 548869)) (node (lf 11879653543) (lf 1135039055815114780) (lf 8560172056890246201400) (lf 11879653543)) (node (lf 1679437) (lf 9372026978707803340900) (lf 1679437) (lf 1679437)) (node (lf 141303419363505) (lf 6789194529629104635916) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1384601) (lf 117653515780101) (lf 792721505682587680) (lf 1384601)) (node (lf 34637770711055) (lf 125355869110316) (lf 140750776565830) (lf 34637770711055)) (node (lf 134154915823812) (lf 140754333909014) (lf 134154915823812) (lf 134154915823812)) (node (lf 2039929) (lf 693636815516778510) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 13691297868) (lf 6789194540624220913696) (lf 10134659219)) (node (lf 31339772813353) (lf 14362001462) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451359) (lf 140754334122032) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249067249) (lf 855762000834707470) (lf 17249067249) (lf 17249067249))) (node (node (lf 51131384569877) (lf 131950321729638) (lf 972867685774458916) (lf 51131384569877)) (node (lf 12819316910) (lf 16107044966) (lf 12819316910) (lf 12819316910)) (node (lf 892971) (lf 639588119208902668) (lf 892971) (lf 892971)) (node (lf 3408183) (lf 6936768486617095995412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3375481) (lf 7010555464011580047382) (lf 1597575)) (node (lf 12550774955) (lf 12482723870) (lf 855787288662622268) (lf 12550774955)) (node (lf 112713499443340) (lf 124803965747212) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 828739303558807564) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 94564845453319) (lf 882802294323183664) (lf 1155085)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 140751984640088) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 16845586524) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360920) (lf 828747003361427470) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182836931263069331460) (lf 16107044869) (lf 846764696245076000) (lf 10182836931263069331460)) (node (lf 1531963) (lf 113262180548666) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 1044959920737026108) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 78071634558990) (lf 3260685) (lf 3260685))) (node (node (lf 10551960982613777367054) (lf 1080958476085461020) (lf 891803991053746214) (lf 10551960982613777367054)) (node (lf 13758931139) (lf 9298086866831360507980) (lf 13758931139) (lf 13758931139)) (node (lf 1859787) (lf 666609716973174796) (lf 1859787) (lf 1859787)) (node (lf 3178821) (lf 846758099175309332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 3408255) (lf 7010609507207108591638) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 963882476215304222) (lf 972880879913992252) (lf 90673421238057828838834188)) (node (lf 113813011087502) (lf 140754333843470) (lf 113813011087502) (lf 113813011087502)) (node (lf 1859795) (lf 882782498147827724) (lf 1859795) (lf 1859795))) (node (node (lf 43433863667727) (lf 1144009971790233646) (lf 140750106083388) (lf 43433863667727)) (node (lf 797232803100295312) (lf 442420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777879) (lf 1044959918857977888) (lf 1777879) (lf 1777879)) (node (lf 14020088513050675347548) (lf 720654012013346830) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893719) (lf 981896877879017548) (lf 8560181050895361425440) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 117661435084876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003056068993060733092) (lf 124807858061382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 8559964871516177481748) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 13825064988) (lf 855780691592855600) (lf 55528894341157)) (node (lf 963883583311200390) (lf 9150548944137946316878) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980517101) (lf 720660612170121228) (lf 16980517101) (lf 16980517101)) (node (lf 3244369) (lf 891794096388620308) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598033) (lf 1105948) (lf 7969885235038023893014) (lf 598033)) (node (lf 130303739076749) (lf 1117012562409111582) (lf 140750239809598) (lf 130303739076749)) (node (lf 1761491) (lf 140754333892628) (lf 1761491) (lf 1761491)) (node (lf 2007269) (lf 140746884349964) (lf 2007269) (lf 2007269))) (node (node (lf 5435957263) (lf 1105974) (lf 10335535196) (lf 5435957263)) (node (lf 64325524332597) (lf 1080977167783411764) (lf 64325524332597) (lf 64325524332597)) (node (lf 12765696388745191374922) (lf 1022425978204897318) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093884496544365527102) (lf 1153018271159943182) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14564139161) (lf 981902375437156438) (lf 6936768495413189017636) (lf 14564139161)) (node (lf 138551150198956) (lf 14362132566) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528037642313) (lf 127558583386204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 7305631310497920057364) (lf 3227943) (lf 3227943))) (node (node (lf 783718705347707014) (lf 1117005965339246620) (lf 140749300269104) (lf 783718705347707014)) (node (lf 15638012101) (lf 9150566962934502342742) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 720652911562194956) (lf 7449927727) (lf 7449927727)) (node (lf 3473755) (lf 828747003898298390) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548871) (lf 3539307) (lf 6936714444521079078934) (lf 548871)) (node (lf 12416524453) (lf 918829986595848222) (lf 8560181064089500958776) (lf 12416524453)) (node (lf 51132458688525) (lf 1144046255204073574) (lf 51132458688525) (lf 51132458688525)) (node (lf 1153054011731837160) (lf 792710505600253964) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1138699) (lf 136348502523934) (lf 87971265642528) (lf 1138699)) (node (lf 97318524510351) (lf 139649520484396) (lf 140750776680518) (lf 97318524510351)) (node (lf 134154513055892) (lf 124805711085606) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872496543863466033208) (lf 6789077437138304417806) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403111059) (lf 14362001413) (lf 7305703374689027883040) (lf 10403111059)) (node (lf 66524279136281) (lf 16107044918) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364353055) (lf 1022424879901212728) (lf 69825364353055) (lf 69825364353055)) (node (lf 1157564759124410608) (lf 882783598598979598) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 18144022421519) (lf 139647037456486) (lf 792724800190939174) (lf 18144022421519)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 693635715870916620) (lf 811083) (lf 811083)) (node (lf 3227961) (lf 792714904586289172) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335443) (lf 3539321) (lf 792716004097916950) (lf 1335443)) (node (lf 12550758563) (lf 1116994970222805022) (lf 882808887232200764) (lf 12550758563)) (node (lf 1695823) (lf 1022398488803180558) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7305757406889440149516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295879) (lf 140749300777008) (lf 81000833945388945089052676)) (node (lf 62125695688721) (lf 11677777966) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108004270019068102) (lf 1022407286104293408) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302006923448) (lf 972862191437545486) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 47832447049751) (lf 16644087928) (lf 1153024869437767712) (lf 47832447049751)) (node (lf 11585104750433446281258) (lf 12483084346) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731139018789) (lf 138001460740158) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 140747018584078) (lf 3244303) (lf 3244303))) (node (node (lf 1297054836638023696) (lf 102258474123292) (lf 7231952435987167510576) (lf 1297054836638023696)) (node (lf 15369609413) (lf 8855419052257054507084) (lf 15369609413) (lf 15369609413)) (node (lf 9224444023323630321834) (lf 5903633720499123699724) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342661) (lf 8560136008302017871892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3539327) (lf 7969840199041750106134) (lf 581639)) (node (lf 97318390292621) (lf 1135019264605519902) (lf 140750105575484) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 1022407285298987028) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723245044590043142) (lf 1089588) (lf 107762474942532) (lf 81605370723245044590043142)) (node (lf 1080961229026295952) (lf 13690830900) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762043033) (lf 1022420480512458788) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719037) (lf 1153011674090078222) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825475609) (lf 112159246565452) (lf 972865486751203360) (lf 3825475609)) (node (lf 33539064504349) (lf 136353133035596) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 140754334302278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522847) (lf 828747003764080660) (lf 3522847) (lf 3522847))) (node (node (lf 95119098552483) (lf 835612) (lf 882802289357127728) (lf 95119098552483)) (node (lf 5973286983) (lf 9150566958536455831630) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 882790198755753996) (lf 15906676941) (lf 15906676941)) (node (lf 3359063) (lf 1044916484390387732) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1106053) (lf 117656670355484) (lf 972859988790345750) (lf 1106053)) (node (lf 8707655931444491223180) (lf 136347495743518) (lf 972885277557784644) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 1022407285433204758) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 693635716005134350) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 117656670355510) (lf 17181130846) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 125351171489844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 137453651968154) (lf 124805710577702) (lf 137453651968154) (lf 137453651968154)) (node (lf 141304358887615) (lf 828740402130911246) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119857170497674) (lf 1144031962157006934) (lf 1153018272636338212) (lf 119857170497674)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 136905372803273) (lf 17181925470) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 8560009907512451268628) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 117654589980700) (lf 7305757431078695960632) (lf 1384489)) (node (lf 6107537483) (lf 9298239994716249522262) (lf 6107537483) (lf 6107537483)) (node (lf 17114734831) (lf 1153009474932572172) (lf 17114734831) (lf 17114734831)) (node (lf 3318163) (lf 972862191974416406) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 6789149499130388987926) (lf 286739)) (node (lf 15637881001) (lf 426014) (lf 972878680756518968) (lf 15637881001)) (node (lf 51132458639373) (lf 124807724097604) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731804336) (lf 8560081960708442816524) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11476770955) (lf 11543085061) (lf 140748227035168) (lf 11476770955)) (node (lf 131404458762415) (lf 8855401020266358947884) (lf 6308986960) (lf 131404458762415)) (node (lf 52232775721031) (lf 138001327013948) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299961) (lf 675618014800035854) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161240211) (lf 14630469639) (lf 8560081971703559094304) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 981896874993221686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2097368) (lf 124806918537272) (lf 2097368) (lf 2097368)) (node (lf 3178761) (lf 1153030365788028942) (lf 3178761) (lf 3178761))) (node (node (lf 52229017165839) (lf 245788) (lf 828753596270444582) (lf 52229017165839)) (node (lf 13624729795) (lf 139654620758136) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 6789068428839538032652) (lf 1958125) (lf 1958125)) (node (lf 3391803) (lf 7010591491709087449108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3391869) (lf 7010591492808599076886) (lf 1089541)) (node (lf 33538393350181) (lf 14362001438) (lf 891816086486958140) (lf 33538393350181)) (node (lf 52232238784527) (lf 1022405085873045518) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 846753702068322316) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835723) (lf 95666437521454) (lf 972878684917268536) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 139649654702126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270018969750) (lf 1022420480244023328) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007707) (lf 140747824283662) (lf 1007707) (lf 1007707))) (node (node (lf 83573018345606) (lf 16912449543) (lf 8560145022098342395936) (lf 83573018345606)) (node (lf 103916399648923) (lf 139650460008506) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 1022435875822960708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 6051207677487115059220) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 131948911951900) (lf 7231970450385677025328) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1080976068271980620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 6936651388628737638412) (lf 7584194605) (lf 7584194605)) (node (lf 3342663) (lf 855765299235373076) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 95666437472284) (lf 1153024868766679062) (lf 1630343)) (node (lf 103915728511141) (lf 1117005965339246622) (lf 104459779309630) (lf 103915728511141)) (node (lf 62127843418185) (lf 1022420479438716948) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566565) (lf 76972122832908) (lf 8389566565) (lf 8389566565))) (node (node (lf 927820697673220230) (lf 117656670355508) (lf 108861986684998) (lf 927820697673220230)) (node (lf 3557187603) (lf 15301640244) (lf 3557187603) (lf 3557187603)) (node (lf 16711884953) (lf 124805576261668) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 747675609777618958) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805780631) (lf 1117004866834595916) (lf 1044923081460269088) (lf 10805780631)) (node (lf 68723570860061) (lf 125358150811726) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755045) (lf 17181728848) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 84672328204308) (lf 3277089) (lf 3277089))) (node (node (lf 8412490009117514285188) (lf 17046683676) (lf 1153030368069730352) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 8855464089352839921742) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 84671791333388) (lf 15906480301) (lf 15906480301)) (node (lf 3211609) (lf 81370169442324) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646727) (lf 131948911755271) (lf 140747555340310) (lf 1646727)) (node (lf 1433647) (lf 1144052852273938462) (lf 8560262135479863541828) (lf 1433647)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 6936642382528994508814) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715087) (lf 125353251864630) (lf 738678305187987488) (lf 10805715087)) (node (lf 31339772698647) (lf 136347495743540) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398229021) (lf 1022420481317765168) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153061709118619838) (lf 1153022669206519822) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 18143888187405) (lf 125353251881060) (lf 1153022670682914852) (lf 18143888187405)) (node (lf 34638576082975) (lf 136354072559706) (lf 34638576082975) (lf 34638576082975)) (node (lf 1080992018976014504) (lf 693632417335984140) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211569) (lf 7231862348601457147924) (lf 3211569) (lf 3211569))) (node (node (lf 7046766631) (lf 119853613269020) (lf 8560136028093227171896) (lf 7046766631)) (node (lf 14698520779) (lf 1080983764853375066) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 7305649320498383061004) (lf 17114718383) (lf 17114718383)) (node (lf 3424613) (lf 140747824349206) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 747680007824130070) (lf 1335429)) (node (lf 3959791659) (lf 112155286749214) (lf 140749837140024) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 1022418279878557708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 7231952416195958210572) (lf 958547) (lf 958547))) (node (node (lf 13624270987) (lf 963864887183458348) (lf 91269800640550) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 11677368366) (lf 17180639312) (lf 7010555477762724118670)) (node (lf 103367511432038939215151174) (lf 124807858569286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185305) (lf 8559964868217642598414) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 29139004497941) (lf 835589) (lf 828750298540867616) (lf 29139004497941)) (node (lf 16644513944) (lf 1080989262411497526) (lf 16644513944) (lf 16644513944)) (node (lf 17181638816) (lf 140754334187576) (lf 17181638816) (lf 17181638816)) (node (lf 3293449) (lf 1044913185855504398) (lf 3293449) (lf 3293449))) (node (node (lf 52231030431767) (lf 125351036698652) (lf 1153024869840420902) (lf 52231030431767)) (node (lf 11953832472922519257092) (lf 8412643151291691417676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958115) (lf 7305577262904345001996) (lf 1958115) (lf 1958115)) (node (lf 3522875) (lf 828743701605318676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3506557) (lf 828744800982728726) (lf 565253)) (node (lf 59927477723149) (lf 16107044894) (lf 103360401899580) (lf 59927477723149)) (node (lf 100949364644899552838074382) (lf 124804099964942) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 7969849200743446724620) (lf 2023635) (lf 2023635))) (node (node (lf 918828891447050372) (lf 981880385204600878) (lf 855787293628678204) (lf 918828891447050372)) (node (lf 132503030849705) (lf 8855419035764380090414) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549287205854838808) (lf 124805307826208) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056411) (lf 7010483402019495477262) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 17046757502) (lf 8560172043696106668064) (lf 1253401)) (node (lf 105015911211163) (lf 8855464078357723643962) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 140752723673156) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326229) (lf 7305586274501646270484) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 136347495350300) (lf 846773493143404592) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 8043744299713359953998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 7969669056758351577100) (lf 8389501005) (lf 8389501005)) (node (lf 3440975) (lf 882786896194338836) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335879) (lf 9060122652) (lf 8560145016600784257046) (lf 335879)) (node (lf 130304812916909) (lf 1117010363385823262) (lf 104459913625662) (lf 130304812916909)) (node (lf 12396716465226540187664) (lf 124804502519828) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712114405) (lf 972854491634925580) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187857) (lf 138547391594548) (lf 17181130832) (lf 1187857)) (node (lf 31339638579237) (lf 16912449588) (lf 31339638579237) (lf 31339638579237)) (node (lf 52233044189259) (lf 1022413883576811558) (lf 52233044189259) (lf 52233044189259)) (node (lf 69826438225983) (lf 792711605111881742) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393365) (lf 1026933973664432206) (lf 6936723459416915230756) (lf 12416393365)) (node (lf 68723570745373) (lf 138552290541646) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454243881) (lf 138003205570648) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227941) (lf 6493974571253223391252) (lf 3227941) (lf 3227941))) (node (node (lf 56628540203047) (lf 963883575726948380) (lf 972874282844225584) (lf 56628540203047)) (node (lf 13490512069) (lf 9372026966613175435342) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 6789122472035066576908) (lf 7584211023) (lf 7584211023)) (node (lf 3342681) (lf 1153049057888632852) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646725) (lf 1089566) (lf 140747555438614) (lf 1646725)) (node (lf 34637904994343) (lf 11543167020) (lf 1153049061109858372) (lf 34637904994343)) (node (lf 16443449541) (lf 137998776369174) (lf 16443449541) (lf 16443449541)) (node (lf 17114800375) (lf 7969660050658608447502) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879587985) (lf 138547391594550) (lf 6789149504627947126816) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 1116994970222805046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 124806381568048) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002353) (lf 846754801579950094) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 51129505521677) (lf 1117018059967332359) (lf 882795692287361060) (lf 51129505521677)) (node (lf 69823216672815) (lf 131956697071716) (lf 69823216672815) (lf 69823216672815)) (node (lf 909421) (lf 6936615359831718608908) (lf 909421) (lf 909421)) (node (lf 3391797) (lf 7010510426915794632724) (lf 3391797) (lf 3391797))) (node (node (lf 3825606697) (lf 1117018059967332380) (lf 855785090444673080) (lf 3825606697)) (node (lf 13893197963) (lf 1117018059967348836) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992464) (lf 1153011673955860492) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359079) (lf 7010483406417541988374) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 8560009908611962896406) (lf 90119)) (node (lf 12416524455) (lf 1144050653250650140) (lf 891813886658396216) (lf 12416524455)) (node (lf 44535388921925) (lf 9298276031209849946212) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057856689) (lf 6936768482219049484300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1646745) (lf 117656804573214) (lf 828750302701617184) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 131952938975276) (lf 972886377472131142) (lf 91277957943850287122169894)) (node (lf 118761350267028) (lf 124805308432416) (lf 118761350267028) (lf 118761350267028)) (node (lf 66527500640313) (lf 5903633721598635327502) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 13690830855) (lf 6936768493214165762080) (lf 10403094675)) (node (lf 31339772813337) (lf 14630469686) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364418639) (lf 1022420481854636088) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249050873) (lf 1153025967741452302) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569869) (lf 131948912361479) (lf 140748494979108) (lf 51131384569869)) (node (lf 17047216314) (lf 16643981414) (lf 17047216314) (lf 17047216314)) (node (lf 909411) (lf 8559928838321111941132) (lf 909411) (lf 909411)) (node (lf 3424567) (lf 7010555462912068419604) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3408249) (lf 7231916392896497319958) (lf 1204363)) (node (lf 11745452195) (lf 918836583665713182) (lf 855787289467928636) (lf 11745452195)) (node (lf 129756131049612) (lf 1044959917515800588) (lf 129756131049612) (lf 129756131049612)) (node (lf 811091) (lf 8560117989505461846028) (lf 811091) (lf 811091))) (node (node (lf 42333143965709) (lf 1080958477495304236) (lf 96767358664752) (lf 42333143965709)) (node (lf 1450033) (lf 113261375242286) (lf 127550328914012) (lf 1450033)) (node (lf 135804250415255) (lf 15234973790) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812360888) (lf 846761401870942222) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268876947) (lf 16107217008) (lf 846764697050382368) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859779) (lf 140754334220348) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 1044913185855602702) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 11677319196) (lf 1153030367398641702) (lf 1318945)) (node (lf 15369543875) (lf 9371873843126332932172) (lf 15369543875) (lf 15369543875)) (node (lf 1859755) (lf 8559955859918876213260) (lf 1859755) (lf 1859755)) (node (lf 3195205) (lf 7969840197942238478356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122887) (lf 3441023) (lf 7231970436092025864214) (lf 122887)) (node (lf 90673421238059478307602444) (lf 981896874993221662) (lf 1153040264479834172) (lf 90673421238059478307602444)) (node (lf 1071970524325265550) (lf 1022399588717477908) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859763) (lf 7969876222341210996748) (lf 1859763) (lf 1859763))) (node (node (lf 81604190059559036492267526) (lf 8925921332) (lf 104463940157502) (lf 81604190059559036492267526)) (node (lf 1080961229026328744) (lf 12482723892) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711885015) (lf 140752723378208) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347516) (lf 8560009904213916385294) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 1026932874152804428) (lf 87967104892960) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 125358016593996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074083391570215076) (lf 124807858077766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490077) (lf 1153003977911222292) (lf 3490077) (lf 3490077))) (node (node (lf 88253503491431971867082756) (lf 14362001436) (lf 855780692398161968) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 9298122896727891165262) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 792718206208180236) (lf 16175177933) (lf 16175177933)) (node (lf 3260753) (lf 8560181044298291658772) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598041) (lf 112159112134684) (lf 891795195766030358) (lf 598041)) (node (lf 130304812884109) (lf 1135026961187029022) (lf 891820483728162884) (lf 130304812884109)) (node (lf 1794259) (lf 124804905746454) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 140746884366348) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 112159112134710) (lf 127553684439132) (lf 2214731789)) (node (lf 31339638464533) (lf 1117005965339246644) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002698) (lf 91266109538342) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 115457101795695841518534718) (lf 6936804512115580141582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120409073868947) (lf 1026938371710943318) (lf 7231916400593078714404) (lf 120409073868947)) (node (lf 16912982202) (lf 131955757547606) (lf 16912982202) (lf 16912982202)) (node (lf 66528037642281) (lf 17181728860) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 720657309608706068) (lf 3260711) (lf 3260711))) (node (node (lf 92370185240710) (lf 1144027563506122780) (lf 1044931877553291312) (lf 92370185240710)) (node (lf 15638143177) (lf 9298140915524447191126) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 720652912367501324) (lf 8523735119) (lf 8523735119)) (node (lf 3490139) (lf 846761402407813142) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 738672807629848598) (lf 155659)) (node (lf 15637749925) (lf 1080959575597105182) (lf 101161244426296) (lf 15637749925)) (node (lf 51132727140421) (lf 1135043453861691494) (lf 51132727140421) (lf 51132727140421)) (node (lf 9445818464107210014896) (lf 7969786150348663422988) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1006739467) (lf 783720902088310828) (lf 87971265740832) (lf 1006739467)) (node (lf 105015240155303) (lf 8855355984270085161004) (lf 1153049061244076102) (lf 105015240155303)) (node (lf 134154915709076) (lf 124806382174256) (lf 134154915709076) (lf 134154915709076)) (node (lf 113643491687329514818043960) (lf 6936651389728249266190) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 14362386518) (lf 792721500716531744) (lf 12013723795)) (node (lf 66524279119913) (lf 16643981366) (lf 66524279119913) (lf 66524279119913)) (node (lf 12913288357382577569822) (lf 1022425979412856888) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3416479) (lf 1153029266276384782) (lf 3416479) (lf 3416479))) (node (node (lf 34636831121431) (lf 1135039056419192944) (lf 8560081975002093977638) (lf 34636831121431)) (node (lf 4765294659) (lf 138554572243056) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 5903624713299868942348) (lf 811051) (lf 811051)) (node (lf 3277113) (lf 8560081965106489327636) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3187075) (lf 8560081966206000955414) (lf 1597587)) (node (lf 12550758539) (lf 1135009369000722462) (lf 1153029269363392572) (lf 12550758539)) (node (lf 44535523139655) (lf 1022399588314824718) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023669) (lf 846753701128798220) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 1135001673023848492) (lf 846777895350665272) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 131953073193006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 972895731106496662) (lf 1022408385615937568) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445854496202495295672) (lf 84671925551118) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84022336846697872777953286) (lf 16644104312) (lf 855771895499833376) (lf 84022336846697872777953286)) (node (lf 11585104751532957909034) (lf 131953878499386) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 140754334236734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 1153049057485979662) (lf 3260687) (lf 3260687))) (node (node (lf 1297054836503805968) (lf 426012) (lf 828759093828583472) (lf 1297054836503805968)) (node (lf 8412634141899923931268) (lf 1026932872072429644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194661) (lf 6051207673089068548108) (lf 7584194661) (lf 7584194661)) (node (lf 3162439) (lf 1153024868632461332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1171591) (lf 119855693643783) (lf 846759199492243478) (lf 1171591)) (node (lf 103915460059301) (lf 1144026463994478622) (lf 1044938474623057980) (lf 103915460059301)) (node (lf 44535523156041) (lf 1022408384810631188) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389599349) (lf 1153029266142167052) (lf 8389599349) (lf 8389599349))) (node (node (lf 113811198713999) (lf 425991) (lf 107762475040836) (lf 113811198713999)) (node (lf 1080961228892078224) (lf 13825065012) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777865) (lf 1022421580024102948) (lf 1777865) (lf 1777865)) (node (lf 141304224653501) (lf 6789149494732342476814) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972959257) (lf 1080976069681348684) (lf 87967239208992) (lf 5972959257)) (node (lf 68723570860085) (lf 139651667968076) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 15234465872) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 846761402273595412) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565667) (lf 16107044892) (lf 882802290162434096) (lf 125905692565667)) (node (lf 7047028807) (lf 9298140911126400680014) (lf 7047028807) (lf 7047028807)) (node (lf 15906676909) (lf 891797398010511372) (lf 15906676909) (lf 15906676909)) (node (lf 3424599) (lf 140747421122580) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187975) (lf 119855693643804) (lf 82469546754070) (lf 1187975)) (node (lf 8707709976289488486540) (lf 139646433280030) (lf 107758448410692) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 1022418280549646358) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 5903624714399380570126) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 117656804573238) (lf 140753058873448) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 1080989262411497524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020317460381850) (lf 1044959919260631078) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204310388927) (lf 828740402936217614) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119859250946194) (lf 1026940570734198874) (lf 6936804524210208047140) (lf 119859250946194)) (node (lf 34638576148527) (lf 125358956118106) (lf 34638576148527) (lf 34638576148527)) (node (lf 136905372803241) (lf 140753059471464) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522861) (lf 1153009475469443092) (lf 3522861) (lf 3522861))) (node (node (lf 2751782949) (lf 1080981565829988380) (lf 846777890384609336) (lf 2751782949)) (node (lf 6107553867) (lf 9372026971011221946454) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 6493992581253686394892) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 84672462422038) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 7305658333195195957270) (lf 548899)) (node (lf 8560118009301034123428) (lf 112155286732830) (lf 972878680890736696) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 1022398488668962828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011597586608) (lf 1153018271025725452) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13624254603) (lf 11543814188) (lf 90170288996388) (lf 13624254603)) (node (lf 96218744414351) (lf 8855419034664868462636) (lf 127550328897616) (lf 96218744414351)) (node (lf 52232775720983) (lf 124807321698366) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456441) (lf 7969669057857863204878) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 15301640197) (lf 6936804522011184791584) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 1135019264605519926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1769632) (lf 101161714303032) (lf 1769632) (lf 1769632)) (node (lf 3211529) (lf 972855590743834638) (lf 3211529) (lf 3211529))) (node (node (lf 52231030448159) (lf 112155286552604) (lf 8560118003799113007142) (lf 52231030448159)) (node (lf 14161600707) (lf 139654889193596) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 6936642381429482881036) (lf 1941731) (lf 1941731)) (node (lf 3440955) (lf 828743700665794580) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3416479) (lf 7305739397988488773654) (lf 106501)) (node (lf 26941055082509) (lf 14630469662) (lf 891816086621175868) (lf 26941055082509)) (node (lf 52232104501263) (lf 1022424877082640398) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 8560136003903971360780) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 11678031918) (lf 101165405274168) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 7896134300734210031662) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108003719927611542) (lf 1022421579755667488) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007675) (lf 6493974567954688507918) (lf 1007675) (lf 1007675))) (node (node (lf 963853893275631750) (lf 17046683653) (lf 1153025968949411872) (lf 963853893275631750)) (node (lf 103916399583387) (lf 8855364999165921312826) (lf 103916399583387) (lf 103916399583387)) (node (lf 130307766132933) (lf 124807723843652) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 6789077440436839301140) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 442396) (lf 7305757426680649449520) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1117004865827815500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 7010438364923710062604) (lf 8389501029) (lf 8389501029)) (node (lf 3375437) (lf 855765299369590804) (lf 3375437) (lf 3375437)))) (node (node (node (lf 57349) (lf 95666571690012) (lf 855766397941694486) (lf 57349)) (node (lf 97318390243469) (lf 1144027563506122782) (lf 104459913527358) (lf 97318390243469)) (node (lf 62127843418129) (lf 1022421578950361108) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566517) (lf 1044912086343876620) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 125353251864628) (lf 1044943975536721990) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 835636) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 124805576359972) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606910140) (lf 8560036925811680657422) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12416393367) (lf 1135019265209892940) (lf 140748226543648) (lf 12416393367)) (node (lf 33538661785629) (lf 13825261646) (lf 33538661785629) (lf 33538661785629)) (node (lf 57731273498697) (lf 17181925456) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326241) (lf 84672328220692) (lf 3326241) (lf 3326241))) (node (node (lf 1026913085091496068) (lf 927853678659469340) (lf 96763197915184) (lf 1026913085091496068)) (node (lf 5973352521) (lf 9150611994532729618510) (lf 5973352521) (lf 5973352521)) (node (lf 9298240007367613317292) (lf 84671791349772) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3227993) (lf 1044916484390486036) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187973) (lf 136348368306204) (lf 972859989058846742) (lf 1187973)) (node (lf 26941189349415) (lf 95669054717996) (lf 107758448508996) (lf 26941189349415)) (node (lf 14564352197) (lf 124804636737558) (lf 14564352197) (lf 14564352197)) (node (lf 7986798679) (lf 7010429358823966933006) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456911) (lf 8926314550) (lf 738678306127511584) (lf 11879456911)) (node (lf 34638307680279) (lf 1117024657037197364) (lf 34638307680279) (lf 34638307680279)) (node (lf 68725718605853) (lf 1130506872374657072) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153061709118554302) (lf 7010609502809062080526) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 33537319477269) (lf 1080989263820882020) (lf 846766896207855652) (lf 33537319477269)) (node (lf 69823216705583) (lf 138553095848026) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117020815994978472) (lf 5903597691702104670220) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3244337) (lf 738671708118220820) (lf 3244337) (lf 3244337))) (node (node (lf 3288670245) (lf 1144034160575987740) (lf 1153024871048380472) (lf 3288670245)) (node (lf 13758980235) (lf 9372026973210245202010) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 738667310071709708) (lf 16040714415) (lf 16040714415)) (node (lf 3457381) (lf 6493974572352735019030) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1153012774138593302) (lf 1597573)) (node (lf 3959808043) (lf 119852807667742) (lf 1044936275599802424) (lf 3959808043)) (node (lf 112713566560397) (lf 1022424876948422668) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 828739302619283468) (lf 958515) (lf 958515))) (node (node (lf 11476885643) (lf 981879285692973100) (lf 140748629688358) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 11677384750) (lf 140753058463824) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 15234973776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 1153003977508569102) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83417800140907063963435012) (lf 1089638) (lf 828750298675085344) (lf 83417800140907063963435012)) (node (lf 136351858360472) (lf 1135039055815114806) (lf 136351858360472) (lf 136351858360472)) (node (lf 17181638816) (lf 1022424880169648188) (lf 17181638816) (lf 17181638816)) (node (lf 3326217) (lf 140747018469390) (lf 3326217) (lf 3326217))) (node (node (lf 52231030431759) (lf 6845349916) (lf 855775194034716710) (lf 52231030431759)) (node (lf 97926681079912863791333380) (lf 927853680270098508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056431) (lf 666609716033650700) (lf 2056431) (lf 2056431)) (node (lf 3309885) (lf 8560117993903508357140) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1155205) (lf 3539325) (lf 828744801116946454) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 16643981342) (lf 1044938474622943292) (lf 90671650296583557193433100)) (node (lf 113813078204559) (lf 78071970119694) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 855760901188861964) (lf 2023603) (lf 2023603))) (node (node (lf 918828891648401540) (lf 1026916381478387758) (lf 103364428529724) (lf 918828891648401540)) (node (lf 132503030849681) (lf 9298239972726016966702) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691900403601495359512) (lf 1022435873407041568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 7305631307199385174030) (lf 2056379) (lf 2056379))) (node (node (lf 1677910037) (lf 927853682350473292) (lf 891800692518862880) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 9372026955618059157562) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074085041039229124) (lf 140754334285892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 675621313334919188) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 12482723868) (lf 846773493277622320) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 8412679181188222074958) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389500973) (lf 675616916093714444) (lf 8389500973) (lf 8389500973)) (node (lf 3457359) (lf 882786896999645204) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598023) (lf 229381) (lf 1153025968278323222) (lf 598023)) (node (lf 130304007577741) (lf 1135024762163740702) (lf 1044939574134669374) (lf 130304007577741)) (node (lf 12396716465226405969936) (lf 124804502618132) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2040053) (lf 8560262104693537964044) (lf 2040053) (lf 2040053))) (node (node (lf 1140973581) (lf 442373) (lf 118757591318616) (lf 1140973581)) (node (lf 33538661834789) (lf 17046683700) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961290) (lf 1022420480646676518) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 792711605917188110) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877013) (lf 1080977169192976462) (lf 7010510435711887654948) (lf 14563877013)) (node (lf 11658617006051033448476) (lf 139651802185806) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 66528037642341) (lf 1044959922616074328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 6789122476433113088020) (lf 3260709) (lf 3260709))) (node (node (lf 88858040197222780681601030) (lf 1026933971449659420) (lf 1153040263674527792) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 9372062995410194464846) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 6936696424625011425292) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 720660612841209878) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253521) (lf 245767) (lf 1044917583902130198) (lf 1253521)) (node (lf 26941189316623) (lf 102266124582956) (lf 972886377069412422) (lf 26941189316623)) (node (lf 14564237461) (lf 124804636852246) (lf 14564237461) (lf 14564237461)) (node (lf 16712130775) (lf 666610816484802574) (lf 16712130775) (lf 16712130775))) (node (node (lf 792721505079378060) (lf 139647037456438) (lf 747685504442744864) (lf 792721505079378060)) (node (lf 93696104703966975552176150) (lf 1135009369000722486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909938719) (lf 124806381666352) (lf 52232909938719) (lf 52232909938719)) (node (lf 17249067261) (lf 8560136005003482988558) (lf 17249067261) (lf 17249067261))) (node (node (lf 51131384602653) (lf 1135032459349426276) (lf 891802891542118436) (lf 51131384602653)) (node (lf 69823216672799) (lf 136354743648356) (lf 69823216672799) (lf 69823216672799)) (node (lf 893027) (lf 7010402336126691033100) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 747678908312502292) (lf 3424565) (lf 3424565))) (node (node (lf 7046832169) (lf 131948912361500) (lf 855785090578890808) (lf 7046832169)) (node (lf 14698504387) (lf 1135032458745266276) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992432) (lf 6494001588452941152268) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408231) (lf 720658409120333846) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p29912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc3be53ef90461f5a9f6c82f0e514f4e4118752a67f4cfc9e98be6a67f13f42838bce893b19dc24e933f0a954fae3e1872190621c829f4c16327cf03f40454d698b3e35a49f2c56b0c194f8e2cf856d0c1935a66b48d2727c61afc59553e397020d544e553e189fa14045df53d78eb61c5a6b4c59f1ad2184a9e8c3cd0e354cbe035932f0fb135a635f93d127ae355c2d48c2b084e35a29efc06b08be4f6e9ed8718a7bb1f5c9edc8230f894f66161808a9ad32d1c2098d688e3701ac38d880f0fb2130a4c1c59f0c191d76411875c930326044c1808aa7af19042cf86bf0c6215ac307854104aa0d920b8c165011505be0b8802702dd4f5626484b0a7a714045e353d184b60da29e7c21d06a60caa9e6c2bb0be20a8a3cec32b0f3a139a247c46d072e0ef2243c4870c6a123a9e5c6bd0be60fec37c863d09d14f261cb839109094dbe35d85f526dd1e763ce87a30fd14f1e35b837327054ece33d93b2a6731af499c53c58d724ce23e7c82b0f9d4f0e23384e8a5d31adc27a92e8a7831e8c3ce53bf8f12200e40c8802a6771adc1b9933aa77b1adc16b8371064d4eee96c88329a970ecc6a553b9a6b616b29a0c52326814ede33885e10dbd4ed607b80d4a76704b418053b18766152a9aed38126b94ebe31b82d9090a0e9401953ad84220c8a9d3c3f108454ac61f2808a89df0fd423384ee87ef1afc9d3834525620b6416d83f6a7571d549d4d32f00d54e9e35f85ab045a08bc957478d8ea6208c3c653a5841e15e29d1c7db0f231fb43c853a188c6127a9c5c4c527154e7e35f83830ded4e762e3860ca737176c36f480b9016164a9ccc5ed0de14e5e34086f0906b1afc2758649068d1c3e3878834a72b114430053938b92109a9a7c6b507da16f49a747138e2620cc3635391845216b29c7c6bf04520e0c2fa86f90c7e0d1a9c6c3ad08454de69bc87cea717119425853898c6e192424453878d7e08a41c185f5067e18fc37c47df90861f7a9aec6b509c613842c4935c8dcb1acc37253858bda1bda9c1c6750dc54e063588841108a1c4c38788330fc2138c27085830c3a1b129bfc10d02d94df6086813a896b198c24442cb88d211ac01942c78596020416344af896a18f425746e18bd21acc33a837d0dc14dee2f785aca6f320ac423537787fa0fe401953758d661b1499a93738d6619c42f086e08a9f148c2a7537187e24d429b7c3830de54db629481e4900f1c4c40385928fcf164c4198843100d1c4638887e6a6d7134c04553698b7a13cc967c5010d664da436288330e261f7c42092cea6d314041f785e70d66186430e86df25aa137a9b3c8370fc10fde20083f6a6cb02840b383f787fe00ca1f9c3f707e600ca96ad2d50fc14d8e017816c873302841cc811500654d861b085d304d54d7e2a9854ca6874d0c423535d8c461b7a9adc5270a5200ca9acc6730a0e1b7a3dcc8190f714d5e2da845107d602a420d5355906a20dc4095353a56a20429a8c5d522054d3e422870f0fc22104389883309e61b1430e84dea69b176c9a5c6b30dc14d2629286610b9615029a3c1bd03d54d1629285cf22054cd699a8840a68720ac40053418766153a99fc80310321f42999c6e726660a1a99ec5930fca2064405533b85ae0c9a36fc6b30dbd4ce633186d0a66f1f7c99ac84310651dc640c8770a6671dc440c8848a66300fc9918128862b0c54035878f265f203c38d532d87220efa995c043040606d40eb40b9807e096c05c53298e6a20c43a8532788da13aa992c0e703514c8e08581090c954c8631f864909594c7e98f91050402445298fc1fd03fe448298ec04102ba022a98dc3e126114c660da81d4a62b4c5489e83d1229544e689c83cb079244ea89cd13f07a244e298bccbb079632f298ac3d907aa44ea989c3dd0845440e35f82250b5900060098001073943c6878910303de43e2878c1f503f643c2984c05326114c460088001046a071a987c3850bea0e1a986c10702ba04a2985c2210baa0fd42d6530983ce00c41e0530782c206c2982c05507c2022a981c11508ce05b2980c6bf070d4bfe13092f4a5fb041c09452fba5ea02ec2ea826aa5f303e40d852f78d3e182c19080870af14bd601f80b88eb720c43ad52f180a64bc2979c20300a606d40f3428f851e4bba978c1e7003a022a977c053040a07a23d7c82f0f5d4bb635892eb09c60ca43ef861f0e2620cc36552eb8d621e4c3cd87130e2220cc3f384e109c618742c186caa5d30cb431584e4a5cf03ec05d46d38d72172c33086d2a5cb1acc33a837f0dcd4b8e2bf86cb10661c4c3c9881b064e163c316457f8afe1614316832725c3207c4158796a5bf134428c52dd88ce4b2e35e92caa5b717dc22652d990861e4a96bc6b305ae19d419792c50dc14b563878844a583148432c85bb25814b4e292853ea5a31d0c411872ca59f1acc2f383ef0dbe188c26f52cd825a0682965c3fb09d14b2629283ad0a8d4b1e32b85bf06b21b1a962c8450f2b20dc3ca52c385a60c9a960c1c50a694afe1f28578a57b1acc3ef87e10e261c3c41988450d8a15f436f52bb8e5220bc3e0480987f611b4278431d8b26211441b880886370c74042831aa573193c2de86c6a56f0b5c19652b590862102959c6630db14ac6277864906894abe277847308ea00ca956c395078915ce03f8085059d15c62b880890ae5) (ReplayFast.packedGroup 6 0x1adc19743298d6e0ca2196c6b706591b1635886c48d971ac436546c98d621b2295cc6b125711b9e35986e689c71ad427144e78d6a139a26fc6b509bd138635a84e089cb1ad427245318a4214c2299c5210a6514d62908534872b01541ca53db809e4f6a9fac05127e90d9635d8364a76b013c9da515b8b8e456a8afc5c722bd123e02a848ea79b08849e653858d764e129ccc6bb27314e7e2fa939ea72f1aec9cb534780a64d1a05cc0fb01714ace35c92b2a65b01549965361844a4d829bec05126f94d662f39358a64f1af4993531984064c62986c04126194c6e104931aa5fb010497e41e580a607920f3c05303cd07ae02981ea878301541e043c580aa0f121dfc055077d0ef602a83bc878701541e152ad80aa4ab237ac6bb0de91bde35d86f68de31aec37846f98d761be20f4c05303d1075602181d489db1af427644eb8d7a13aa1a3c6bf068d13c635e84f089d31af427453c38d7a4f0a36ac6b90da902f601f80bc817700fc05d41bf8a5206fa094c0410251035e02780d681b7013c06d413780a204da09dc051027504e6028813881b3013c06c40d3809e034a06ac04f01a902fe01f80be826b014409a45418a4a15022a2c5250a89074e02181d283b7010c0ed41d78086075a0ecc04303b10ebe02283ae867f1afc19f43418d7e0d021a1c6bf06850d1635f8344a58f1ac496345438a4a150a2a3c5250a8d1b6635c86d88daf1ae436b46d18d721b42277c6bd09dd14fe2e1853e9a5f1724697536d80a64db26fec239046a37f2a04c3cb0b3d501e069809b280b02742d65403971e2acc1548a8aa7f70f0429383970c954f9e2f0854c872b0e541df53e38c6618ec35253db813a03529ebc04f00a60a8298ec50b178d09062dd81c504814bc629485a703ae09b2973cf0704fe468a357c67f0cbe131c35446ad8d5a18bc35751939c7e3ed40ba9130a32305d46ea517b899a12ca8bac6a50d4e059418c516f87e211228b0c65f08ce192a8aecb8907662daa87bd0f702f205f46d250f79faa05d47304fc5a1ee3dac173911e9ec73d9c73784331ec935866f08f63030644c243ecfcb1cfe10cc7e248418042008c0b647938d621e4a404d2b50fe11c4e29185e50cf207742a646f3808201148c846c78caa16dc24ec6b10d8d01b603688cc86cb19f437941e39ac23d3a036c1e31a5e24cc022853f0086246444b8359038a0d940f1806d127219f49b7406d80da01e403d81e3008a14fc48c8d2f112e071418c88e100ee010c03e917b22ea0bc4978916080db078c43e849d1266011429f89191a5e225c0e2801b00f201b409a807b063223841ac85b70cae1ac403b804300fa247c97885e122ba0ccc40492e50e2621028aed16f201a0bd48ae476d90321db28c8c4d1090d457e01f80450855078e46681e323253df62f7844a83c701e403d831900da00740f18041008622dc470891f06fa077497391911efa0b9c8af52e78db60e2a970c1dd23214b0e10f92c2a327127449c867d2731456e2f7861290131414286850b1226242c404890e9adb118c27e84e08f7f20643df4d6989fa1b7a6b0d0891aaf05d46e547938e261e4a6a6c429120934fe35b821f06de0c9a3fbc2eb0f031fdc40c878086cb0d948bc4d2f807e010c15d822104d9207e4158461103d3476970862c99e34fec0354cc9851a0a4c1a34c8580d64fec0584c658bde18324c1c2bb06d51bce2f686f29003010401f80451b4e14b46cd47bd808601148ad91970a5a464a318c4c90d4914fe292853e8ad7200441587bc8a7f19742b5853e893b127402080450c8618c44c14c2b90321fda4c1c4d109150e2635d86bf05260e2247fca2511d70dfc57d47d7808e03241c080ca8e5317842a5471990461c6403546398f9606ac3d087568b3f117426bd3db00d5127647586310c724f8c4c1856f0b3e184c6b4849d0b5217e466487d70d461ca426b48f980d64f5c0e348f38fea20ac41c47299a3a05346ab80ef01f603dc15f8c2b188a023c02388f301921ca4417874f035923ce35d86bf03260e2469747d79aae18c431c85a9199203bc3428d6107ae053c22e87c510461f5c26148eb8c6218e49f189830ade167c3098d69093a16a42fc8685085a355c66480ef11fe1aa46b083d7029e33c41e188f31a9a03dc026843101164c740ab8c65190a23ac47c4cf19aae35841eb842d0c8618e424884c10fae208c3e2845f19e223cc25980f71a5b055c0454cf1880a0efc996802b1a7e10449738c2a91ff355c47f84cd011603dc62284351ad923fe6ab842d078635342188d6c8b534fa42d486a891f3040c24c84c1026223be3e9873f905e1cfa475c6bb0d7e0e1c640818f1a59135e26b808a8b5305849f3449d8b3e154429085a9009e0154223849d0d4623ac47988ee903b20dc40e862c91e7355c6a68433188923be321805100aa18e4259895b1ac212646a648eb80a2321224ec5a9009e167c02a844700a21af435d86390c621aa424e8c8511d60bd468e48eb80a633c224ec4b911fe23cc47c88eb0bc2140426488ef08c60ecc24e5401a80229fc1a78a78a8030d4c1ac8ac6a7ff01ac38c88230eee0ad29e9d3d30e854ff63ea873590621cd29fdc7210e2d4fe63a981ae8e631de43f68730a7ef040c09853018d764c029fac15902691e1e4158786a7e719649f8c82b103f207c316477d85d6)) (q (ReplayFast.packedGroup 6 0x3c055552b80ce019400880152a5554b62528136aa5702aca718120aa53024c05d5527813e05b2a92c7610e75548e04780c9015a1cae390872aaa43023c065551f812203cc06a551d8c4218a4a8dd34b258a0c9aa8cc3fb09e1545e10581d6aa2b08340ea52b1808a4ac2a89c3d701de167aa88c46d0961543e3fa868aa8f713f4a3d550d91e614baa85c0e301c2443a7bac0ef01ca3ada6afc039007a00ec7ba4ceb9a8633ac2a48d5eaa13021c0448320aa0f020403f8320aa0b021c190550387ba4bdaa80c7f5108d53fe0d981c6a9fb095c0ea54fb86a226ba53fca7f06960d344d14a7f94fe0d5c4df54f9852603dc16254f786b226baa7ac35b134551fe1a2947f068153ce07c80bea9e3055409c54ef81ea03623a0c7350e8153b6049816ca9d702640b654e981e602faa73c34705b604eaa72c1fb2751538e3928738a9c301fc16654df84520d1aa6ec3ed0839536e33486e2a9b3043409b54d785a20bf2a6ac12d05f952e633494b8a5c717a497154d387ce15eaa68c1c50cb214c240bc37f102d533e16893f0a99b0e0437154cb8702532a415c34f1055532e2f486e4a993196c35454c78cd64fc2a62c2210545530e11085aca98319f426886a4a97f17d41c186f8a97b0fbc2f5843ca9770cd432554b98d8a4cd437154a386aa528aa59c6570b7e52caa5bc67d0de9515e32b9456a85b16f4a1654b58cf2077438993bfa77e0beaa59c3590d9552c61b88b3ea95f4e0437153118bd64c42a56c22f068552ae38f8832a7574eac0d454a98e321cb2a53c5ab04dd5296096867b2741528e9758328a943056409c4a9b840e07a253dca7b06b60d5c54d4a7b95f20d7453d53b982d2059c19e93b8a93f1224243949d8cca0ebaa4dc46728e552662328488a92f4cdc271549582c20c82a49c3a509095246199816ea91f1a0437c548d84c616b2a45c1550269522639a8716a90f173c2a354858bee16b2a41c333070d4bc623384ef02d24bc2a40c225067d51fe114838aa8fb1c4442586e2a8f719a43278582a8f316dc32a86c4a8ef026c06d5475845e0b2aa39c3f509d14de627a84e2a6734f0c2cc93388b074af426f85830b121b1499a86de893f4de424f54718f461f12a37c4b90d1151b62338484a8d74cd424e54698372074aa33c3910779519624e93bb0651518e1cd946188ca1212a2fc3af0909517609a802701b5516e41e86c4a8b34d9c26f545786b61b2aa2ac39d0f4201aaa29c6510a5d51468b08689289f1f34412544d903a2112a25c09901a551263878826a88f0434a22c157026911c6238802f077d510e10a8574a88319442aa868aa87f084418c47e187de118c3f087fea87b1c743b481de844f0a8c152822703cd50ee3e787e2a8731de438e543782ba04a2a1ac229067d50cea1684e2a863026406d542fa64604a297dd2fb255550b699b86caa85704cc9d7c73f0e29133633f8085099a1ab49d786a8a8530eb423284c50cca1212a13c3f1271b17349c6542581324ed2a11c09901a950861f88442a83f19f4378541d8bea4e5aa0dc5f50ded50662de86c4a82f173433283ad25a550562e593c4a827193ca08c5bd09e6501c99b86c4a81f1efc3f2540d8be64e5aa04c5d10da1501e23184f307da137a9fbcec9031e3a7a9f3c3ef09bd4f3e0868134856f1c743bc82b688e312bc256847102694ec623684e8a75f19742ba5383842615e2999c5f30de14cc607b80d8a623086c40544458b42111297dd2210d0e4a9297bc39107814bc616d93aea5d30134a044c85806e32123cec6b70f394b8e3599332a5af1ac497152c3809e501a95bc52525e14abe1f692e8a323056c998517b8d7a4aba2c0c03f25f515fe2c0857ea2c319dc9d84d6d84224bda6abc37325ad332629193e690871af48b0483782f24642418c6bf199120be0bb8d5690571adc961482980924fda394c5230e51208e3598d6c904319fc8bd481b8d6e4f3a40cc1570631205e3599382901f07dc988480d841a0c623fec093260514be290852e823f00e408f454b8a46152a0e4c03b0391072e01d81ca838f00ec0e3439f807a0e7a1cec03d07390e8601e83a0815f00dc05740ab806e02aa056c037015902c601b80b0826701240994131809204c2097c049025d048e01c8122818f011c06340cb808e032a064c0470191033602380cc83c3012c0f041df8096077a092c03902490e8e01e83a2824300e409047f38d6e4ada1dbc04d076d0ed602683b48dc71acc371454d8a4615323f7c8370fe51c7e421871e8f9b210c3fe47c790861f323d5c80f0f551d9e40787668ebf203c3af4725901e1c92397c80f0e5d1ece40787c68f63203c3d947a990461ea23b2c8230ec91d0e41187428e6f208c39b47a390461ec23c1c7a30f051dbe3d1876e8e9b1e8c3a647bb8fde1eea3a5c7ef0e951d1e3f787469017206440548059032205a3fac82b10511dfe415877e8f5b20ac3fa47a18f421eb23eec7a10fb91f2e3d087ca8f6b1e843da47ed8fda20123cfc7ed0f3d1de63f687788ed31fb43b447618fda1d823d3c8310f4d1fae41787ea8ec720bc3b1462d904218b238fc81b0c59164e406859280d71c7c035471d8e3a01aa38bc71700d51c5638a806aa6bf1764291935e865714141bc83290c561acc19585910c4a162c373940b908a1f8641b87e109cd0c9e35b8326865f) (ReplayFast.packedGroup 6 0x174c5008b490a261b4260ec15503612d2650086450c66174c5a44b878aa62e325a4c485008a3c8c322863309122bde0ad81b095e3051424b88ef826223bc25e44ab892a12aa500c5d32c122bc46598a011a352bd62a98b86940314943838d150ae2346457a8a012bd627e62ac855f13f12bd60be8179183a314cb008c9095e3174c118960d2bbe08045a48af1029a2bd457b95fb1846098412d8cc7189a314401d8c5d07b217ec49495f0998f05e466b8cff05ce57a46a74af78b3a1c243064af5ac1a2bd4384932e95eb174c9e287072bc52bc65a495df0a4a331c62587070e123304afb81831836098412d8d5b1962577457a8af10aa62bdaaeec525197a17ec577855515e52d26aef85d32bba331c38387092bc61a1c65f847f16915776aef85d32c161c1c38495f72bc605341008c230d0e098412d96012bba3282b00d2fd00e2280aaeec1190b4a149c0af84cf098a4bf4b0095dd0782322c6538c9f01ba327401d84310bf64ba2afbd5fb1401577eb068d6f2c1a14a438387092c220104aef961312fa079cafb497d82a625f2b09c08525fa32aab08cd65198a31840bc89af2bc6583e18489b6ac1b1494b0587070e1215c2b05c5d32789582638493c4ac0f0f2c38b56058a4a14a4aeb532f8ba64cba611c1a7183258140be8c230d0e3072b02cd150d0e3562b01c6450c661212b00c47f0252108caffc027017557f66488c8b05ce3122afdd5eb2bf315644e655f7990633bc68c82f5136d57d60a08130abe7059419155f181da0adaaf7c027025157b63228633091157ae29289ff0aaa27eaaf4c5fb15b12d2665e8cc10b4a14942118cb9081e2d1c2aa8b48abcf1494294820f03ad579616186128fdb1fb438e485d84fe555242cc85910ba022a42bc85510ae022a997c59d0c19280e020932e940314944fec9fd1406154c50055e38a4a15c45c389d1125a2dfc5c685532bbd578642287950651577e6b28cc502f2309c6558c6100e24bf260bcc17184a05d462f4c1782f205f460b55dd98a24bf46474c1998323304612817518be561c6514c19abba306c0bc8c192b0e305aaeec17d0306321cac38c4aabb7079c14f55d58e325752aecd439055d575e10681d69ab732cc65682e718950b566a38d5b093231fa08dc11b05aa0bb2ab4c2150631309e6558d6502f205f46308c27265f041c984c09326b54ade2928087010a15d2791c08101fa03e495b4f0f8cc21b62766c5db0cd24d2a0dec049037a3a7a622d32f097912ae1eb8431076a12a6a388458854716542cd82a2840f173c96941bd80963b640268f15188a310c10381e7005a06f425584a9261204da255c04d1e2a012c76c820703ce00b4a968f2325e63b3432f86652ad23bd42558f2f11b70f842bb44ab8cca197c25586871e1e236c24182e71d0554b60ac952c840f012c76c92f31d9a013478a8089010a081c79184a5078200bc09b420780963b641038ef504123cbc04284b90d0e1ab446d82e71d0625f6082812889571a1c296897c895312a4255864aabab1d4c0d65309810e021498455d3840e079aae8c10502a604daae7c1b503a557363319408ab9703ec97a55c985b208b419f52f18a8e083c969401f803e13ba1d2c5d504e1007e00f86490c6e4bc41d2848d2b0f057c97e51778ca2561a34dce3522ee08dc8df46958d2a1a6c32555c78b8e03e421355c581ea512aae1c675269550b6a0384f32859185ea3586de8c2b185c2ca8614a2c3148c8b055c182aa04daadfc6c5266e4f9aadec6c528921a22addc2d10cf61c7aa2dc7110b62516aa28c5dd0a461564a2855b9a8921a32adbc7cd106556d641d88050bf956ce03f8134ab6311b42564d698ce635a2ad7c70f09394fe638c93f8ab5b173c13755ab8abe1a22ad4c2e10a61569e1cd852eab4b4f04426934aa593199496455a3ab0a14c2ad0c0e9055e02acacfc7210ee95676ac28688ab371a24a27854aab334d2c2c58326902b1a2c3fa8814ab2f17b49cb5595900e1daaac9c2d10e3d56461f283aeab1f0ecc9ac850710921efc21c55838dfe4f12abdc5db0cd2157cabd934aa8eb1924ab8947506894b361bf92cc9027560c42447ef8fde204aa87d50f108d56362af85312b17561434555899856561e2af852eab0b1fbc4135583900a17faac0c63d0d5555fe32b834f09394d4e9a986deaafb0eb4246557ba6a617f2abcc2e7038d55de088810f0c9555d604880f325ea02eca8f80d329870fc42fb94c2aae7559c38a442b8206048a212c42b0b32109231cc0ef0c721162ab8c2d9045a0d12ab7c7910e7555261e4838f024255241ce556d839e55ae2e78540aad3055c103831eaacf1d8c0ef827501a5559601b80eb0e29128e25183c0aac7039c01b804902061c5c39a955caac3166c2d58426aabf058407a92b0aabb05d4090555b8b8615daaacc38f0739112e03f80ba888b11142255557809a012483455558e3a1de415854e1810a5382aa9c12f002a077aaa8c3e10785553e2f9916eaa9b18bc31e8488aa9716542d08426a9871754a6155498f421cf2406c1611019551e2fd92aaaa8b14f41365543821a4fd2aa0c3cf0e3154fe2cc85ab04d554f60fc803b0092050c9d4553b88ee11f432555398226192aa9bc103024154d60dc81d6aa67080c0f240698a7a15ea033c06700ca01a40e387610e761c9ca98c11f2a5f))) (q (q (ReplayFast.packedGroup 6 0xef21c6c3c7079646dc67a8cf707a20f5c8da91bb08fa128c32540c38186041c85140c38f42030a139c1610631030e81180c323820e348dd83db04e63e1422591b92d1a012401c8cf519ee311407580e52cda381a139c53b1f09030e7c280230742030c0a3814b220e4c148dd40c3ad26030c3d78f850202048439c87ab097e101413991b507a655641d191b70a56236a25fcf850f5e12fc1d095ff08960404afa42738202048439e87dd097e112c01191b92c860f5c06e80ef097a4ac488381552d1d030e34287af018645947c2844b0202048439d879104e646ec35191ab05ce0c5a139c7af02023e14090873d0fba1a1413984c2abeb0374afa43a19c0e0e843d781011f0a12fc22596932beb590c8dc54ffabea46fa982c3e70d2d1ebe06191651f0a1e8481187af220e0e348dd966904e604fc0248039089604049d487390fb2048c17391ab0986462e342831a8f5f3e143d787a12046030c8c58e07030646f2139c3d7237109a6134859b04e5462e09f9165089604040138023005a58ec07c92f502c2160411891ab04420b9c09187390ebe53fcb4547af8f4a0f9c8dd83e5236a0f848db838f23720f1c0418027093258c43d79613085a10ccb4140c381861e9681187a1821a428a29dc14b2d2512fe016804b03ce462a061d699236a030c1e891b881870e3406191b72d3246d41f08f8523765a74295853b23564c1429583e1027e0404017967307461e943d387a10e7e1f5439e842b078212440998309097d59ce013840501765a7a982c13f009200e422581010046037438a806b2752582439f87dd0f421ce41d1842b2d42441c0ba8e072ce604bc18484c28a7714ec295813f009200e4225969b00d61e841d18405260a01fcb4b9690ad4301fcb1d969f9c0e10448dc569199ea33dc85181152d22192a982c13f0896009c00d9305017605847039563220d5a7601681d6ad37006c06e930502c259a48835699805a14f2061cf85005a5a641c691bb018646d429ec53d03ad0e8607591b88187126409f80490072112c0808027005a0e3c0eb852b07421e943d387af0e7e1c5c1da824701ba10b40619682ad330f34b495631827e0124225802707ca46e48da95652c62381a225c44b235607cc8c581ed005a079a34bc1632c75112e34b91c103f6459401681ed03a6075c2e781f523160794110826f282e009c22583188d2f008c00d802d004e0b2c67a8cf70636197c34b864b2d2f044c85156958a7a15dab49c38d23755a4634b831ead1f408cb46c497237d5a2e0f2918aa7a74f4c0d6568987c20f02b43c0f901755a1607c92f4ad07035476d568181d61044056567f828e0644b10567d8d0258e2b2fc7c50f861e8c390965f2c270f2c1da4741827e1d04b09567b811e037c06456798b86183a1b2c70106c959de1ef83bc871b0e348df56758ea206bab39ccf519ee0634b36d5751db558860819620871b0e348de5663812203cc05d438dacc6441c1c6966981de46e21c6d673098a598c88396692cda0e340d55673acc6441c2699672871b598c88384d3071a59ce0bc90a325fa3e121c6c38d237159c61079304871b1d4439a84c52cc6441cb34966d099e134c1c691b508fe3e140908101020604dc811438d8eaa1ecc3a887a707a2103c31c839d2cb210b41c683bd236d59a60c89668acc31c843d39660acdf11643e287c10f524fb41ce8013019159b6b319107098a134c0a381411f0a408cb35c105026d59a6811963f2145599e23384eaaccb17cc37b56638a26470ab30c41502fa0e74b2fc013015959760498580aa830134aa0565b8036008c0455659879610c422c556faade0492b2bc415015959561c983aea64704a432f9322aca719fc1e05651809a0e3ca2a564f842a15daafac1912be94ba60fc803b029a03bc974564d812a025c2d6564b807206bc3a887530e6a1c640048120a747130c9d18316ac9314f41d75647886a065406455cf8406573ab22c7530351582601c9608ac8700e40a583d72c1157962e495e4ac83198c36a563f82b25362b1ec0f325e958ee01f80f9011558e62f986f8ac6f193c24e56358b863192b19c43f088216b2b18c3c701061e94aac84050175091e24c8130847f08fc2c2824680d30f94034562f8a764caab16c71d2c571e441885629829604849fe84bcac4f00a4069562588ca131c32f848a8e831d0409040058f624ea400283b4ac4703b4aea562182f2587e0d59329024120be4178d8cac3b09ac13880fb0175586e04c935aa61333bc98448ff91fe2cd45898371148523fe47f837306f2286a665cccd1996341c1748c52ac33038461d56178bf632f2571c54915c5585609f9613820604ba5bdc55916f52ede2a98bb6abbf577c69d83d11aa5584617494feac1b182c2b85609a7521ce4090560181e657ee04880d2abd7010c01f8270aa2f14942949516999b333462a82e11899333617182e7199957a63438b8caa0b149410a95050aed578e01e803b19a1577e1ec83d51a6523e60d988f8abbb324c0bb8c48a65f4cbc38b557b81ce03bc61055318e321c5c39187352a614cbe39a81249e4700e401e8c589a3703dc14982cc9403174c50086330db133be010806f017521762fd885c99bb337468081f119dd33760ff81f519b9331e3a28130984717ec67f4b498b5e55ea500ca012c161c1c18d4a018c66) (ReplayFast.packedGroup 6 0x19ac34557158b9a150ab89c3fb09d92f462288bd0ae23200c8b0558d8bba5c3a312c5b5038a157cac685310c4a1fdab87c4510bf91fbe3f785fcae1b1adc3f187e927e24f042c7832e8fc31f848b0570ba2aa3b1c0cd9006ae1316642d58270ae0f010c01f8268ae0b00ac017816aae070f8c28b570187e2109a0b9c7af02e5533e33794ceadff065488c56fd818a140c77856fb810a01fc16251279f5238cc0ba9126adf339bc0cd8f329d773aec7fd819b22515bde209845eadeb06040c1912687270e4c2014ec39d86400c0cd914eade73bf482881951d1d3bf60c8818d1df95a4eb49911f1ff2066c75c5693ad2640fc0ca8e8cade33ccc7b5819b1cdd5bbe6f48d77033636b29cac5dd27295ade0ee96b6addb15642ff56eba60e0204a4a56e984520d0a609c4eb09da19242d583449807304c60185551815303e2af8c0eadcf107c21085acadcb0e0ca6f506b876641aab71c67f09615b86a709216ab1b16bcac644e587da1392b6fd64d01755b76b46816cadb703ec05f56d98b2a168421152c9a5920d12b6bd0a91e9605e484256d59df6449c0c6904ea6c700ac9b156d387ae5b4603587cb08b1464e0418087036135868c98d6102f205f46cc56cf8aa25b360e08540ad97082cb5948118f9a2042b64c159026d5b1e2b9921781fa06c2904c213059d300690b903b093648225fcc559180102860508093084d2fc61379663298920d641a85ab09d92f7e5fc8bdf09f62fc2b62cbdd17ee13ec5f742438152090ab61c5a109d15b0699093f5096d5afe16c9595068d5af62bc8540ad774bc42bc92d2ad735ac404483e503a61502b5bc66b0bb215642a6944f0d154afe2a092bf0a8d5ad62e782550a82151c1f29382ad6703dc16756b18a8e4bc40e952af9006153a2c9c3ed0b26202c9e087e5255d51666b4846309fa516442256af812602f2143c1dd05f60a1c3b8c7710f115ab62db86550a614ee61fd93b888e7100401943ff88e60ffc27456ab87ea4d42a4bc3ed09e6525ca3c56a98b5e157c615880522ee103c2fe53bd893a4eec9de535d8a0a13dc9ae56a7ab2a55c2b52c55f277f543c76648138bb616bc766855f10251e760ee93bf0e27155438946e5844217242d645898a0a1b94371858b0b12188c3ce561d8cb2157cb4e5595805200b40b6543387da13cca1942438552086caca8242902b20542ff42238052088cb0e55858b7619642af969d2b0a53426f9c0a906ae37cab51d5011d995a861ac821b05524b1c120876f107d51aea35934aad3f19f49ea482baafe4eec41551b985a646e2b4ec3090cde1a2ab25c1472c954e8e0a893a2a7731afc9dc431d8d660c72b48c5b12d2158ae0fc962aac3f051cb0f5621828258823d2c0eb0f4959461e49650800b013400254518cee5142a89c14f2a251f8628187e0a7f701549fd55a58cea5692afac3d72be954e61ed953899ef19a467b566181ce5982426c50b1099558e0a09562ab1f179cac7551d8b0e5472a51c4f72945133604384ccad2b0b5cb4a55c38bb6570aa7fc14929fd591e0729646848f0514123561183de5842984c03f261155760a3955caa47037ca91555f842a557aabcc145085553ee0fc957886970d2ca7d54f586b253d2a20c66b2881530638194c0ad1703ecb454483841e120a29ec20f0a7901a61078068ac930f94b24569b8412079ab4cc681297d45de2d79176a2c3178c8b0552181be5482a7ec20b29f9542e072950a9eeb03c47ba4cc98ce23322414c13f10511ca63388728acbf03ccb2f4bc98e0e2f22152c709054958f6048963c837b011c0de56978ba24acaa33c3dd28cd4cb61ee932ca633010c98c55a586e6569499d5695843a0dcc193431d8a460c749b95693831a06447785691a8d6570a966c67d25995a3e2be85852a355a361fa93b082e308440b8568b8416095c16756838416074ab39c2130af559b61eb80f10e2959a6332854489070f94b4a447b88f6120c325565f8122547c2fb80d2ac8707d429681b3039158c62f782ccac27004c065540584560a6ca0255ff8b321122afac43508b154e610081510e3154de2e48610801b00f43d48719001a0e72a99c0fb236952ae07b944aa08f52ac82383d1209554be09082312a5d54aea958066a9ff0b9c09254aba95641241e5904a813f028404f85aca957412c1eb904d07220f1c26283c0a60b06d4a99517ba2f6059c01944178b7a0fb42798416a59b1c049cc4be981ee4b0a5e8c3eb082d2f2632d940894d3515c16894aa94c318d431e86a894af2f245308a5709f629a25e4cbd11792140c5f44bd18a1213fc5e842a58b8a4f1214ec2a50b460a72787c5cb1e1d4b262cd86d8909b4b343a6884d25c9236e46d8422a377142c8dd5291907630ac29a51c181ea508a8ddc817259a1d2c42551b9869a0ca28dbc0f9236b024c97a50a39c82060c7db4f218b6255fa67bc64f0c2d33d6790929108664a1a46dc5d525ea10923eec63d09d11d0608187408fb304fca9b47a5acb210c4b2f44c1a7521f6426040c38f4a030cb4947af822a54e2061d68d01851eae2098183097f023c25f47a181be381a39ec5710a77173496444bf81be02b21c6c4312c25030e1c691070186112e042808103610e36024844b020200bc0a090a3022a044c0838f85007246e4077838d27521d14a7f44a3807a0f449d443a1885a)) (q (ReplayFast.packedGroup 6 0x1a1418d857f166a47c449e893909ee13e45bc8b4f07ee5a345b68a4326fa04b4819457f8f321a142bf870d2e9115fe0f089d50f322e5c32787f3151a0d5416b83250cde1a1418d979115be0d9c2bf8d071a122ad437282bb2a7e0704175877f0f0620e441686c725721a2cb7a8b828fe70d542df849d10664b643f9574983c22e5c4ea8355064a5e44ba4481f87da0fac5bc92dd16bd1e660f082a51722198c4ea82d70d6e0c94337979b151a1fcc3cc87971856207c5c183631e1d537627a94dc8fe708741a887f2af3707841528b910cc60b5c35b866f0ba64accbc88adf0692194cbcd87990f2e30ac3bf87f5103e0bac8988b83038215449a4579b83c2174c95983490652290abccc39b02321232ba4c31b2e915bd62a89417169d50b627d942c9a7f171c309457f86de078432782d70cde5bd456f8d3f10561e5c2db857f0b7a1fd45c1846128de2d3abcbc48708d20ebabb3c1032c1118b6329862d103a1e0c41382eb2d9e1a2ab7ac34f15bd0cae1bc832aad7f1494bb353918d7e4e421cfc3d5073d4c2e35e930aabeb05d4b7a55d7845a5afa012c0e52be9007e012801e8a9f19c42a754d18b765342aafc04f2abd530632f94c08fbb1bfc3ee41b98372575aab9c04b2ae529a632b8a68af2b02042bd47f78b7653440e287f68efb1df441357758aaa301287bd0f7229e3dac0c18de88fbb1f7436897750c5e168437847dd8b2a16643ee86f0af2716549cb579186122b7a987c6f1261e1bd2bc1c12d20bd5a560dd81eaab570d3c4d755978e0a273aa9bc5ed27394fc637f8705171d4f1e3828b66a72b15642aa8aeea6e7172cb9e432985ae0dc41944713a8f256dc389534b8e0a565a99dc309153934fe16b8d3e9aaf2e0c2af8b90865f16cc9ca41e1865e07841b993731d9a0a945c246d7a7861664959458791e61b12197c37303c21b5c337934b0b164fc46ab933b06e619bc0f0934b0b0e15f42c593c705ae1adc1974d5787f6355a9f8c3730cde07849a585e716ba56ac4e2533b939256ac5bb46d78c9e194c56e44db857654da197c32f0f2e4f049f8883f09b61b1499d458f8b8a1c2436b41e183c221143ca96951346163c53c569586965a522c7c3732f0507860f0858f2f1b174c959458faf1a163cbc7c34f06aa26babc6c37315ba5e0c4e9578b87220eba103c665040d5e262ed85fcab3f567c15757878c22108cad3c5512b4d51be3329417075a1544a378484a6d7051447743018096012418052d38bfa4b4c20c43ab8cca123424483ab26d55e160bb8f40af0721143ca91b8aecb122424684cf075d5a760da853cabc30ebc24655ab86aa163a40fc7f5103d38fe2d08428903f1484328881f1c7d44c6329969c9aaf0dcc16b86b7065e355c27487970b0e207a71fd1772a3a0e6c25c84849bc338fc0c3817f1bc138fe898817b1c7d547632895aaa98b0f8c2464bf184422fc2962c4c50a2916262fb94c486570cac9628588a6770dcc9b98b8897cf142c5f341e183c20c941b347db844217c415d829e8ed316ac150458f8cde193c99d44938ab245820f0c2a503c2194c1b982d7092507860f0837305ae0a94249c34915b2578476641e1869219bc1b982d70b1e54743fa87870efe546c184969d05da0bac34682fd05f607d4081813f07b6124c0d984bd0fb61f4c3b4873f03c204c42f0976489cb13d4272577f8a0e2d82b47c5e70a021b9a99dc2d706e65a3c24e933b2efd09662cc85a10c1d092612482590b5956b611295aca97b0314a5e54d78612535abc0c63d0de15dfeb47946aa67720cc2c592d926755dd6bba86d0aefb043c09d56918bb65a42bbdc5b10d895de61ae9126aeef011401f8428aeeb18d42745773805a05aa957d57702751f4695787d0a66b506499a9358aee34bcc14f559d8abe56748bb543b825a13fc9d0943b09c15dbe10481e89a3b16442c68d1d065d5c361b882d72e195db62ac854aaed719a49cd52d5a5aa35a2bb4c5db1ad15d9e2b88d6ead0f024cb434781838a53443c082eeaa370ddc2f4821f2a355d961bc95e126950b7629882dd0d15523ea4785a127615d8e2f583eb100d5c961f7972488a7114c15b57618b4609ba239c3ff08e613a2bafc5e70a1a1b7a664c55519915d762e4826e8a9f17842a756bd8b5e202ab5cc1d32d725af2badc0f501a95d6610282c8aeaf4cac1505755839e09b2ba9d3b10b424e5aba8c1c105d55d3e1a3974d8c7e1be2accc83d2831163e359858e904713f4a3e8822aa3b1e5ca8e458f8b1e18b49f893c12a3b211cacc458f8b1e54729c8c5f1272102be04780df015d1b962f886e488df12c4257846f077d5d2e10282c4ae930d9c8fb57478d021bd2ba2d1531fb205d47325743a4a23c040cd9054ae675ccc1a357418b8e5c029d7d3af026105ce04f8172ae7f06046e255938cde564ab9ec0450086151ab9dc68109595ce62e383f5084d531e29194c6ae6f1cdc3e257358b4a192a260c3db09815cce112836aae63154cb56572f899219fca88572d8f4e1f0a1cfc52d073d560631a9580ae570f6438c57298bee1122a6ac67b29a94b4e2a8839b25a55c9e31b863f0d555c962f5880a885f10bc40557238b5609b23b3c1df0ece1d12b76c5d92dd95c8604481e4a7d74fac22c571f8bb21564335854cae3b1a04ad8571b8282064431c57198f8a1ea41cf57178ab2) (ReplayFast.packedGroup 6 0x4c9cb46846d2caa021c1ee92fd2e9212223dac5d5274d133659792dd099a1f745c744cd947a1ed45ac8b0d070614245b38aaf018a273c993833302ce50c42668b8d15b20c6c1ad83091dcd1336381846d2d3e511426681348f6b523c3da8a3d0a124f1c37bc6f7210316849e147b5a5ba2d623b8c4950932420236ec413086a548a365c5ab0b365dda313c5d30db10a269d987710511164e1f693788afb01ac38c87b50e5a584c1db44e58d961c4427b835107da164c27284e30dba15f22c9c21d06a21ad427285c10c4e164ab9ac4f328315ca61ac8616ad7b14240969068887b0fbc08e940f0879504632b9410a95b034ca2594aca77b0fc4b9445e38cee178a278c6bd2e6a13c296bc5bf27791f9e28184e28f271484b5e462981ee0b32310c5210b6e1f9c363432d8f260cb230dc6270c36188431492d6af5314942bb55c386e6570a3cdc5b109391b2e1a985bf043a1e6c41e84f70d96187c19657a785b208b41a34f01a0aa06347805341874e12322f1c5e32681160e23184fd0ce6160abd2c4f90b7a515a970c37b25c151f604980328b1751f4271457d8c5618742c5857d0f260c9aa9bc7052a6d5e8e2af855517095e860fb82af0eee1d7438c800b038d5e7e025882ca777118c273481b86a6206c9dd86c6ab3719b41d985e32b355e7603782ccaf370d54a32570f8bba5c3aba8c1771d014c462909310ae9716ac211563781ee0a44ba540a7814e2c4aa24d4492c6d5a8e33496a2a8831554394437786ee5d42664c83b1072200c3fa8cc905e25102bc8c37f160d5a8eb51951cab371554acd575186fa2beab87c55f2e1d5aa6b549458a62316ec98852e384364b8aba4c6350c5e12b2b92c10702d51e360a681af0f1a0c42a80c6692ed65404a8e571fa4ba064c79249f18ce627c210fc21f2e495c463829398a9972124a6547d18fa21282955c57125555bd633a8b0ea77b08741a993bca80f13fca0347e5ae221f92b56c3e1041e15eab44c6070b5958c62d186f8ab73171c9c855998cd616c42ac95bcaaa716c4b8f95b70d89543e334950f2ed5301e2ac8553180d538e32f86a8a98f021c04293e58aea1ab23f6c5ed27c915a63f68568a90b17cc221543387be0f029f2c5c327c95026a7187d8a7cf0eb421253d59e5a063484053938ce64e6a9abc4f702394b6627d94109aaf13f4a084d138cd21b7a684c6650a812fa637f940897a311949ea4a6988920fe4b44493daa0235a247cc67d0df123ce3df843c905b07bc47c47658e861d94aa9481f811e031a3fbc25b2a651fce12a95ce8f3303dc5f4963101b11e0e09c81350cfe55da3bec3e3008a013c07b81708ef7599c28b862d82b64bf220dc2db068d0c2e6ee81831ebd029e0538b970afe2cd4342841b16f20c6cbc88adf05a20a944ea830b08ce2e44965949b16be2d3c228966706c22a344ea8b4f01525abc70f430ba5663c3c2e2830b1705106e20d8ade845f02f4b57822f0689106e20d8b83014e2e5c33782d10612194c3169697282e14ec1a4855103821df4345462d8d0a0c6c18482d1014e2e5c20d8b830b961ad433189d50afe2cd43378b4f09ea3c3c689834906c218b4546846108c602a45b68e23098a02f405f84890e8f009c347c07f0251114e0ee8b8a883727540538b970afe2cd4bc88adf05a20a9418544178c0a5932185c6510a56355c1858a8d07ef0d84bc6430b86ae1fda053c0a713a90bfe27f9410847f17bc9ce40a7814e070e1ad8ade831308a4a4240a7814e2e442d8864f093a20e43fa818907ee1544a0b8d5683132d3c0538b910c9e13e4a0c883b100a1db43dc85b1127624dc40f81c316be4b745bc82ff151a0d74054841d08360e6c22b8455031215446ab85fb2cd2070411f41898c9e13e4a0c883d0e8e20cc3ef88390fea19bc344868b03120c2c622846309c90bfe32784f9283220e43fa877f05fe0fde8988ade85ff029c32785511aae173c332979115be1504168835b2ea1070e5c893570bba11445e88a8d0bfa0e6c2a882071aad062e3889598831319bc186868f029e052c0c5411d88c613ec9f3411bad5a23cca3c40a78d820fdc1b597910d0a0c6c2bf8b35014e13dc27c8b79169e5a341fa92dd09de2db49c98a432a3e0ccc9be825b025a4f3481090351d1a0a0c55a40a78afe2cd436083f706d62b7c1ad82d12f221a1418d864f0cde070c5a785bd0d9620ec41c883d0f721dfc3a382ed05d604742298b7907da0bfc08d80a7083603bc0c442ff85a2193c3588463298e2e2a08dc66f2f2215fc59a864f0d0a0c6c56f83f70d820dac0e18b4f06b616f4365883b0f7220e43fa82d10efe0bb4175811d08a62de420b811b0f0e24ec49b877b188a07bc17d82ff26d60674a19477b8cde5e442bf8b350c9e1a1418d8adf07ee1b041b581c3169e0d6c2de95b90d95105e327877b0d1e0f641ea84168ef70f4c1eb841688a708942e485f9127624dc96e8b5f08a60aec55a90b70666290c1bd91fc88a70fac0e08231236209b40fb80a5083a106c1e8845283871afc0e18b7907ea34549c986e52aea0e2c12d8ab51dde47f414191b083870d6c16886b1127624dc689920f0ef60bb4175811d038214ec5c185b7038629a42318b6d098a48541eb8c4501d603c4711825b23611dee358877b0efe1c7c41c846328ae2db42db942917050fde56f835b2f22)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac65c8c93a5f2307a3b1c1f103ea33e43b18d3a9923324461b80f70526512c64d4c91833634e25fcc04b03ea1c5a3b1c5251a7a1a7cb0641df98b2190467181df2a2e077466882e7136515b607e856d05ea3074639456d8ada315c69d8d3d0d0e1d8a2b6cd3d17f20c0c31d86330ada2c3a5fcc0fd03be09d41098d3d0c160b323b1c5131a69077e0ef8bf8860f012c66895e3036650f20efc1df05ea25f463941df860618ec319951703be0bd46398307078e2e546458d3b2fae1aa4be58d33079634c2183cd3d0ec632e4a8b81df05e234a462c8cd105ce052479181f30096149454e8ad515ae0a4c61b80e1275220b43c78231062e0c1c647c5551a75322e29283c7172a2e2c69d4b95878e2e541e7878baf9634c23b1d51703be0bd463980fd1839077e62c814903e633440d982e703be1d8c3c5831097f307cca8b8cd10366077c3b1878b17f232e46458c8f18b205241884c8f92fa545c6688bf91972322c0f981b303be1d8c3c58c7302860c42645c2e7242e056c62c4bf99a6603bc0a68cd10366578c0f9804b0a4a077c3b18715078e2fe4aef4c578d0a1494b068d3c98130244ae540b9812202e25fccd3d1717084c3058574970f5f1cbe28d1f046205ec0554b8386e62a8a589c4332a25260e48c94d1112d1a9e31d86332f6e1a9a4b1c555170d183e0c68c3082a7183c0a9836d13062ad495b8b130b3a169c323829f14860dc459a8963067d260e589815306f6290a418c5ff26aa1e6a229c83106d1054e0a98b12860f182c645415388a62ad41838bf902a6258e2928b83172e16dc15383490d8e20ec402896313062e424b1cb8b1812258a320c529040a079a307ca8d0c810c1e1838ade8aaf02140d844b381ea2bda183c5a70b3a324c9eb8bf902a612cc292852918ae25f430782a103ce2a34040808503da4bf46488c31191e32ac183804706d606c46048b8b170608c46438557126e57c2307cccf192e0a643074ccf808214a42938099020e00ca62bcc9317f2054c2ce85a718ae4bccaf3829f06ce0ccc6678caa98af2fe40a984b318ae57f466fc33306cd30162d885b71809333e2a884b30c7618cc0538c090d4e1c2c5c84ccd899204e2649c4531569322e608920897f314a4500852503b2322c5fc8cce991714a4500852503b2054c649833317f2322a649c15314020d8a546c5292d35054e546815297f32b7c6818b8282a72b7c259852902a6337c0f392f3010a332c97e8c9282a712cc68385250a520bd46388bf9026a02140a981d719992fe60868c92951b2fe45008adf151a0d5c4ea4bf995be2e5c1ad89d492c717642ff4641814e12ccbe4460f991a319c17a8c908adb144c35544538a5209d40f5845307163382259c4b30b3a1494293856d0c8233ac5fc939d12c6183c04383ae99d713449f14bf997f235ba320c63b0b3a169432286470c8218cc18d870b0d4254142448ceb2eea4fec221577592fa4e2a675d5050c76191429383bf095a2e2c25995050a4e0efc4c68ceb16da5dd46a4849912fa320abbac5251706154c5c85505810e022418c52b7814e165cbd55291a52235026a5cd4b1975183e2ce859727c64eb43074bf997f214945c6977518194a466a9854919d1352e65785491989336e2db8655252251e25cac3d507b634d20b2c1650d420c824c6c5292ba525b6698852d19a5258e0b2859d0b2e13449d686108adb58142b686450c6612142d4c6a1063515b625985251ade34f466d852d1705029e0538b948967085425992b7063112cea82869f0d4615b431d859d0b4a1914028804f00aa263422384b312c6352c4b6456dafbe54142b6869f042a18ec31997e1127216a2bf0d5050d3e1a8c28f445388a62c4abefd5050d3e16742cb8612afbb2cd41b78b12afb70f9cbeb57d9990e05d462457d784265ea2be2c5250a525f12beacc1f082634cabe9c427075d5f46292821507ca15dabe7cc1b196208dc6565449a8921a2abe6c20526d9342e03d80770589315e6678d0b05ce315a3f3c3ef0fcd4f6629285290086082c9ec81d4af97149c25283c08b0f161c2974c2398463592681c1c5151930a666d8d03046e30a2608c525010602042ba4c098a4a2e0c2a98b8a97f32fe42af855318212fe62928bf918115f2631d863309a21aaabe3c5250a520954be2c20b03a95f0e07a81b0ac2f3314b0b8cb0af83335c2968d36af7f191431997bd87c61222bddc00f2ab9586e086961aaf73129422157b78c761494319857104121aa41f38574aa5b17c4a9657b588ca131425a57b3a12a05f46ec57b1af623dbc0be8da8af6305e4bd85187a30e47a411b8e66a6874edc9a1854eaf63060c6f6573395560aa45414341ae660d02affc5952bfd5ebe1ac835d10b15eb623284b4af571c1c9e257778e061bc2a3dc46328f556d62de864f0ab256d4a0c456f8ada15bc045574982de05ac233802908e55b0694a8f2508664a2ab4fcf1f086e4a12accc64f2b315a3694e928d08663cb2b38c3eb2b1d344e2f38d12ac270d6c3cd552d8b920aec3095445808659c23bdc3df2a5a129401783bc88db4f0c262846d0ef5088e2e781cf044513362668b91288a28f2a91c05100aa12daa22d3c30a1a0fec5ac53a792fa12c29bcd3790a16141c529537994b614345e153278c7e5b023bdc77b0912121c33293268ef713143bd5327898a) (ReplayFast.packedGroup 6 0x304224864509d22ef45e384f71ac631ec0cd8a508b0f00542d285250b2e149cbdf97d2881310246a884331a8d15b632a85b70b0d0b5616a856d092a125c63a456d9a86126c63c445b82aa5362002c089018200542ce85a51986112465e80e5086a4cb465d8c4b198633040c18185183632d43fb82cf18d6126cb81932d262e32ec62586450c66122426284d100090b3e028810d1915028634e8570800b2f042928bbf020604fc29383af080a2f1400285550e721d14662812302665f441848cb2800b32f429287b3000a116c0f685772c2d0226044862d1985022600a82cf0b4a03042ce8449265a102423f86450c764cb42568107008a14942cb85290a4e35646a284951782256c9ad80a1075e02241f28d650a92079c67642cf8b4a191427482cf1082280a167c5a5002a11fc060859d0b2e1124213932d0812191431d8015265a12b41674409886a10dc6a042cf8b4a19142748b530b2e13d427b8b99174a13f4ac18152802b18ec2ce85a50c8a165c00a8c591a6e580c2048c371936041c69c84e9059e32e428984c5278a34cc21184490de210d498481532faa4cfc5cd84f713ad0c1e39580aa859f326c69b8307081230dc69c8195002a316408385a50b2e34cc21186dd059d1026027801518b2333c64d431387be5f2a183c01518b205f460f930d14063434028805318e6338c17a88e4859f4c2460f41df94da29741d98a54839704149ad4015839600540ef8cb902f234da0efc1df183e03e40e580150b4a165c69b842317f107be1788a9e83bf072c1678014839707bc68681fd03f233e4a8b8cd0802b34cc0f78d0d02920054639810303be307c183811f0e72072c3af8762860f07bc68685250a520b9c1718cd11a3e0a0613081d883bf00546398103009234cc0f78d0d029200e460a859d0a4a165c29480eb0396047c17382e319a2545c99595e703b233e46718d3b2bbe18441188a0105ea17ec6428b1d2aaa2c7c204828104ee18820e5c103009234cc0f78d0d029200e429387330e721cfc9d483c72bbe0f2c69883c1092204cc17a8a8d19c5005669981ef1a1a052408c803900a21e2c42d878f0e7215b41838c37008e1c5c3ad885d19a20b9c08f8c9b020200540e381cb1916307c11b8cf91366077c1898c57191d322e2948527007e51f242ecd330ada1e2c1838c3703de545c67c80471a1a052401c85250a524cacaf381d919c634ec118885c860f01441838cd10086586c64d430790b61ce41838cf91a6615b43c5805103de34340a4803905ce047c64d8009002a586c38b803f0eb6307c11b81c6860f01440f78d0d0292545c66882e7023e326c08083072c3515b60f78d0d01ba03c407280eb01de33e461b8c1f197215b40488ce30522034a42dcd330ebe216c3b1c0f101ca1d8c67c8c3719c630a6102829126d930262fd8b8c90b700e4699878b03de34340a493a90096338c0f78d0d0a4a4cac66882e710b51e2e1e383d707961e2c69a46a18ea21cd4a7f430780f204d215ac293289507be64d81ef19f22634671803900960ad43ad876303e20c1c65c81470d4209fc61b804f04ea1cd429485272896026403b80f30066307c080955c8d4334cc60486a127fd302664b8d3c8163104c0584bf98306326ca948c1e860f0c1c98380f9059e307a183c16103de33e415a875b131a338c3b18721060e324a5c3c0f9260d0c1e18380ab011e30dc1b2c0f5260d0c1e2928529046208dca8a8cd083df07bc5fc42cf830634da0f7c2cf186e0c1c60f808f056a1d6c4c68ce30ec6012c35087210072051c5c3817519a207bc38c87530356064c6948c9118e6511c64d4307860e1fdc64d43078a521494a7e8cd1131a338c15a875b1a3e584411895cb0126326a167c2b50e6a013cb028cd1172a32e40a382cf007e02449ad81010172347c1748177023d0b3e01c898d19c60ad43ad87632c0a33440f786a100962e5465c81470e321d4c39a8721183e05d4a978cd103de03dc10882c529f20b3c13a8d29060e0be46398157275a0d940a9837f26491d8e69985250a5203c407280eb19f230dc60f80b929fa302468f8cd10462584215ac98d0072338c02582b518e604fc3b186a10e2e34cc07880ef19f22fe665c8b95842209ca350c3c70a4a338469942b5856a322c67c42b599c6012c01c859d0b4e149c15381f1056a0a843508b950106033c07a83bf197234cc69881472c0d2e560ab85a70b3a0a9c15a82a1026a009c06a81390d42338c0f8804b00722e5469a814b0e2e0f5c6994b958b3a1694bdc46a181e234ca15ac2b501ba03a40718c1f2bf630da15acce303e233ac0ab804b0eea00e415a86a1172a1c5c0a58ccd1a692e56153815700a214941e38b951a760854a21869f011617e4021803f18520ac2350cce3009600e429286a10e2e0f1c5ca964f1a751a860ab8147036232e215ac15701020c8467182b51a52055c01c859d1a0634ec5ca8bf9029634d43508139272e0e2a681c69f1a7933ae0ab8ce3009600e42928275191633e40f8827f186e04d401380d30106037407a8cb91a66051c38b8ce187ae577c69a86a32c9d322e1088818856b055c67182b504fa50fc67c42b599c61dd46458cf903e234cc0788d3d056a325e29285f90bf634ec34f8570991734f4108815719c6012c01c8d6d191634ec0b281f51a6a052c38b8d3301de)) (q (ReplayFast.packedGroup 6 0x18e423f8c49020a1fdc07d80150c720f8c23f80450b3a16943228647024e013c048935b022e5f2c22180d4824f04143fb878f0622049c6188c670a521494a7e80150c7211fc07d804507c605c408287f72bfa327c2ce85a502b25f2c0458447042608146468c9d195610cc5714127824e0012188c00500a2319c093c1030c1e587a082c0fb0a521494a7e80150f1e18e41f18005008a16742d2810506221df40b883a900a20154223873b024e31d46178c6d18e210cc17488d2824f00140a381270fb11cee00283a91a9e30ec63b818d2c4119061e593a88623005431c81050f1e00140a385290a4a53f423f8ccb024a1cec3c880fb0c82018c07783a91a220244614831119d20bc406982931a55190600a8639020a1e3c00281470a521494a7e847f19960494093c7352ce9041600a863908fe14a429294fd020a03ec3c783e3000a011462e80ef024e01440ac97cb02e2022c62d8c5303da01341e5814d27f1049e00280150c7211fc62e80ef0a521494a7e8c4d0f1e311c0938ccb18a619040fc8c4f05ea1e32093c0050282005431c847f18ba03ec3c786dd080a0f8c022877d02e230b402a818d18b60f2c093478f802a18e423f8005182e1d043fb878f18be05fc62a478f800a05e40bb8d228e83005431c847f0e82001215ac0f705691e064c684dc8e83328c0bc8c488e67353c0bc8c5c8c7300140d38516839701440e545878cb21e022b4c3d708b24f7425e44dd809a012c67244d5882612fa1d4c0ef2c31049e6168c5b18ba10cc31c4105807200ec6264005802a041400283a92f85001600284dd024e04121a8c2f30e81049e093862d1861049e28995ec820b13740028015186a0d441f28127020a1a7cbe841278a4a2e2a082c01509ba001461a810506a20f943228633024e5ea434e8488824f32cc65881fd197a03c462581490072149c29283e5075e013c02285a50b2e14a4104820f195e32b46ad804b024e32fc21380910066040409187390e764ea4b15931705ea5f2c6354127897257b2082c5250a4e0d441f283af009e01142d285970a5211fc65f8cbd084e0f5c0798091006604140938c6b2562579c0a281ed042a08241098cad196632bc658803b05ea06cc078957286a30d4423f851686a3331465e83d918960d4460d80eb0ad213540a4814b19661df465f44d589aa32b46148caf036633140fd803b008a321c6148caf01ee013c04c961b18d655cc17c82b5196d15a665e8351183603ac6258cc507b2135465681fb009e01142ce85a70b2e585c30897cf04da22a42b4961b18d61e2c0c18cc08ad3306cbec89a486a3312c027804506a204fc2c38c6a86a3013c2938529008a02440198cbd198a135465681fb0ad203c4658960105260d442c3d61b190d0d4665b8cad185232bc0d98101012203cc62586450b4e191c635811705f21fdcab38cb5067e1ccc3ac82e92c22047c1a88ac28ad3598c66284d5195a07ec01d8cbd07b215a438c87c50e2e1cd402785270a52011404880330202312c20295ed0246356c3be961708bd15a63228633009a012465d8c6b07ba5f2c24444d5998a013c022859d0b4a14942cb85290a4e32f41ec960519660804660878f1896545c36e8039029232c4b0b8611084e03c40798091006604043eb8cbf09aa1a142b49609130e258c4bc4569830a58f41308cb489ab0f8c65e8cb101e2585c66283d9008a161c26384d52a06022c65d8203009a352c2b447d79966331431d863309721a1c35585868f1f3304b028cb3198a32f431d85a50a4a165c294863308fe32fc35586870b0e53f4be38c1b084e32d40c3841313b1161e2ce85972c2e18445c644dd800a005428a847f0dba16742d28597084e1314a8184432a3e310a044c59d0a4a165c2b897d70c2500160028089002910260f8823904fe568216acd5308663522002c005002a161c16a8409197511362ce85a508910b5606080150b3a169426e85a50b3a03042238525002a11341f286450f1e15dc3eb815502c6208416a47d7802a0f94292857510d6149c1d785a52b8e4ac23c7c0c10b3a169c109820919f63394150827f13511136060859d0b4a11342238d490b3a14942cb878e8f671c94055478f93c2277c2a9855513c62794385860c8f1704fcbb342d585aa27722c3c0050b0d1b7632285250a4e18ccbde83ae8b0f16941d8859d0182111c4e2431d81f22bda002c005063a321a204c0c108990c760028409063911362ce85a509b90c7600a844d265a161c1f18c9d193e329c219831c8b0f169429285970a4e5f4a278c145093231121d4c5250a4e021c042807f02c60ea41d7444d8b4a1674060844d0b4a14942cb852707ba5f4a204c0c1002a16742d2840909bb11249964409800a102225bc5e10c2d0ea63228633075212240ad965b025112ae2558ba509ee2e6a255c4f509f22f3a204c0150112329c204847f063b191431d84ad0c8e18cc27885a50b3a030422385250b2e328464e8c9f194612540728bbf17822ef427a84f709ba14542558025178e004c3e08a012b061c249f68a9102a62f0c06585bb0436176c3eb831c881303e4af6816303610226216932d0811001606080150b3a1694044800508924cb4204863b0b0e0b3c32280150b3a16940608449265a12dc8db8a010dba0b543b1c16325f11cae6b18d45093631ea36ec59d0b4a) (ReplayFast.packedGroup 6 0xc244c842b180f201dc020803f00f601f4bbc97af2daa2142132c08f01be0c1c40f424192ce13f44b741c7928613f44a240f38a42201c3b58240819f2604283895c8123142c286895900bf010402284c5090d016e330937280b312fc21993ea80af012c0239557203a3a6c067805700b6370404880590b8e173498c805f202641fc079902d046e22a41d4907081e703dcbac4059819e555c02c85c3072a41c4025901d0122033c02c85c32632404c02d8dc10822226c4a482370a5a40b4303907e80b341c402c907f075203ca02cc0590122016c6e08057019e011c74d804b203a082429b853920c2404c208889b046e40b407b82c881e7024402d8dc111522544054887480b3024402d8dc100964074aab931900be404c83f83a912f2254429680592f164182048c05b1b82033c025901d2aae17542e485cf00be41fc048805920e20ea44a84091819e173c2ea95572f16418483895570096407406785c90b9e017c83f85d500b637041d4841112a1016e067804b203a555c838805b0baa09942e485cf2026017c83f83a907c625e202fc20907c215d202dc0472c7a3a6a02cc3dd20e210448304057808e3a6c025901d0522033c2cd92f30562015c13480f30122160202bc2b1019e099c6e085d30b9e175411881c7009640749799013008e3a6c148902d04ea015c003805900b6017c02e88e312525e84ad0891b124224d448386792f4a56dc9af42b1809640749799013008e3a6c148902d056208dcb1e8dc08563071c0238e9b0096407414c80cf0b2a555c45288a9056222cc37c88f90d0222b498d855920fd0ac6025804d2685071e025901d25e6404c0238e9b052240b413a80cf0b32002c003805900ba320463f85f90dca171c2e294e91b8208dc15888b10eee1dd43ae8721038e02ac1ad836b20a10f8e2968395a0c20a5e1ee978a819f011c74d804b203a555c6408c7f07c6020c24182970536033c1ca85ac89070f8c040804b03d240721d4c3a90bf640b21f1d557009640741f18c81008e3a6c2418c7f2d2a58ca241c0d7005600a4b9083be87c7011c74d804b203a555c6408c7f052e5014b1980d4875317e4025901d008e3a6c14882050c510c4613f82ae859f4ccc1e142b381ca128a0e5c6b90d7e0d9a0e4c4790902192a0d9c2e71f5905c631a862f2d861bc20acc55f0bb616dc334939b109233dca878c2b2b5104be25c8514824f049c937843324d1049e21b843524cd02e6002839b2c05018e002839b0c6604ba030d57b056603bc1d480b9009e30a46908ce900c2327c294852529fa33545018c5d2c2208c4a99406181de001429482b30a4a53f466a81270a5a354c1d48c2919d206cc027803f01224d6c08080b900c2018c06e863b0b4e191c3ac875f0e72056463b956702e20bd46958d11052635b4a2580d726660d141c341599a4200fc0e4412781de14a4159852529fa33541d48c2919d206cc027803f01224d6c08080b91a4201840938d2b02b21d643af873902e231dc0e4c2cf0396577462e82e9023d05c603180dd05f2559a0acc1b300c6072411895ca824f0acc1d4809101ba049a097c6450919049e14980d2820b0e3c1da40a18ece04ba00ac7210e6a5eec0564005820a005431c847f0dba16942cb8427062205c41f180051aa6340409381fd1a3100161f181050142001410081ff19e502861ec83cf02b23502002c48306220284b258004890705c41888597002a18e423f86dd0b4a109c00280a1028e00e408284050e821ccc0bc82cf07b233fc6118c7b03fe117c02484d687c7165c08281710622005431c847f0dba169421380050142051c01c84050c1e1a8409383d907c613140bc950318461e049ef4127814200146b2812702f201341e584828d43041429481ed03ce3372241c0a10f1632ac1678c8287c7120c2ce8597020a05c430895f6824f028400a863907c600146b28d492f96049a307c4830c7216742cb810502e2184400a847f000a1cccafb8d528907134431c41718c7200540b886a32fa105c61888597002a18e423f86dd0b4a109c00280a1028e00e41f1852502e215c460885750d3a131c35381ed041e540c26e84830c1e1d040bc91b51a2a335c6768d4504620b9c1e5882c8c1f00140508147035e592c3a883cb0e6a1d5a241c0a1002a18e423f80050e66344466a86a10c1d05c618880050142051c01c8105002a18e41f1847f0b3a14942cb85f90c261a74241857703da08240b8932d09ba1cec39b87190eae0f2c3998d1129fe33523abc0a1000a35146698d0f02f253fa39dc311000a02840a380150c7211fc36e84050ea61f14307845f079635140bc81ae8c1f0c4400280a1028e005431c847f0e6606ba188c105000a0ace07780ed19f906b607681ae82e316942ce844302b300540ac86388143005431c80a102b31314a8140a1800a005431c847f0b2e1b742d28c5b084e05643a082cf188e05040498405020a31440768c5d0796028422f87cb0eae1f243bc81ad031a30b407980d32c7a09d411882b282b3005431c847f0dba1014002810518a203b462d8c5d0796028422f87cb0eae165c2d28427035e050462382cf1891028608280150c7211fc62885250bf217ec63180a118c1041600a863908fe1b742d28597020a109a093cd6b2cfe320a082c1050fee001409380ef193d049e08287f7002a))) (q (q (ReplayFast.packedGroup 6 0x564334951d04825daa0acc2b10bb625ac6b48972819f199432f80350562010402292dd090e017c25c81591066033c95a82aa82b301ec2fc807d0cbe19942bd864d008200fc021879b2ef60564b098187030a150c46b4159a936219a01ac2b100f201dc03d807d006a0ab4326865f0cca5decb9a84f900be21bc96e885910d221b443888770a0e0562156c0350562176c3ae82ad0eb20bdcbbd84f910dd0bde32786f312e50ab63ae861712ca5cd432b88d4806b20cc95a80350c9a101a01ac833256a20ec40282b10b62176c0218045006a59a4332973d0aa2185c3ae85cf0bfe0cbc15482f7113900d601a8833256a0ab4203c6170eba0cbc37088ed05ef0ac437085db05ed0cbe15885db003622ec3ac88bc855b20cc95a883b100a30ac15885b10bb61acc00d865f116a235c46c855f22ee3b342ff85fd080e09e43c9403590664ad402080450b720cbc332860f006a4b74243805f0972033c155c96b26b22582067c833256a20e43fa82b10db601e403b807b00fa19a4bb5951d019d00d641c87f51076201415885b10bb617e400d8035117a25cc427840d0d4219a424885ff0bfa1a2434582ab055a11540a88c448c1f16e419786650c1e20cc95a88390fea0ac400d86e1117e5874461460f8562176c3ac832f0cca18d431785b91076200c47684c5095a0ec447d88f5288223da197c833256a0ac42ed801b0c2e0cba206c833256a0ac42ed801b081916e641992b50562176c00d8041008a197cb12832f8eba0cbc206c8bd12ca1b8417b432f90664ad415885db00361d6445d86e111d90ac6158832f00be25a2197c01b056223042f4860f0d6619cc3ac89710eba4b74332895f12ee0cbc1f59359114e4c44424424586b216f43f887fb0f5a201c3b78839048a1034a5942b18c521b74307801b056222d444788bf038a006c44788b50d8200fc021885506d637ca158c6dd0b72228444882b10d8e20cc95a86e1112516e639985b9258e20cc95a86e111e91cce03c807700f601f4bd7821b0bd2183c359807900ee01ec03e86c70c4220ec61587330152102c96088588e671b1c41992b50dc220ec3b6860f043616f412281c5118d1b7630785bd0dba1394399882b11991cce2e48733069257ac11289008e671ccc27285e90dba183c2de946b0cd219cc33a88ed11f6010402296248e67195432b85b88dbb006c45b837d11c11a9e31489188c1f249c8af89048b7318a446b454390023642272c01b116d0f8e2e3806c863f176c2ff430780921e2a067c0cf12cd006e379801a85ef4d644748d6925ba23c2164c5c30a850ac61ad88528123016c48c401b860e1b7400d86a70cca183c4bf81c505ee21e40548079007e010c03d831f059237c200dc01b07c61b7432682f7060e17041189401093a20cc95a809112264b7402f890b26b2243a048c3e310c21394480401b87c616e436e864d0c6e0c1c307866905ee1ccc489807900364b7402f813700ee006406a85c104620f8c03c807b00fa5ebc1b581b1093a50d4158883306da13e495a86e301222142399c6dd0c6e0c1c118860f09b20dac399476783ce0a72399c229003600640b683448dbb185c3ae89130c1e0f8c2dc82f7121e13f4a0989328c2f01040228465098a122a183c07b00fa0f8c2dc860f0ece0bdc30b83071a5e15ec36d870d0e661b742aa855f13091b764bb855912e90c1e3b388af060e228432784f32e6a228c2aa86dd26e91d9e02180450cca151c2e788968c2f010c02286170cca151c3ae85cf113d185e30785b905ee0f8c36d807b00fa225c697870d0af6185c48992dd1215185e33487330d42017c30b832f12ce157c4b4461792fe157c4c7432fa6b221143878849100a141c3ae864d0bce16f430b9419069213e4b8382a7065e21ca3aec041008a119c246460f8082011424384b90cc61234230805b054a5ed430785b91226246449386510a420f8c33486b32a02547427e882511aa564c47645b985ee0f8c020804500be25ac2dc897b00b619943148991091a2e3423385db0eb225ca2dcc05f12d60bdc1f185b913220a943078b8d12e6176c1f6945909ea21da2dcc2f70b72017c4b583e30caa1d7469788ab0ece355c4b9476780be25ac33992dd12c2179c283972911b11d7602f896b05ee0f8c5c685db0eb225cc96e896107d61144ac789888eb30fb4279945885ef00fc02282f7084a254a17bc043008a01ec03e82f70e82251cb3486290af11d5e3348041008a121c02f848d0972250c2338689127a25123a0c03f008a109217bc03f008a1094328852107c619a43a084b9098a0bdc41288332a3a253c69782a51132255c96388d085ef250c1f186b3256a1f1c9ac893f25ba25140e3846327421b8c38f82f711cd1d060208045090d1cee18482d105d51cde024942a8e6700fc0228e6924fa104494f46dd90763324615889329a2231a353c66311b91a864b8855f12dd18e632782e905ce5122314c043008a19942e185468c1f119c02080450c0f198c24645398a424fca1f1c3e31271120e11c916887c70f8c360807900ee006c00c81b110c2120c480816b06aa0d9c020803f03c5135e2d886c887c724cc37f958307c659049b784bf8ba60d8a251c6490919120ea5f83e3808201141f0c62f0c7a12321eec1fb07530f54ab143958d025442183c5b70b7e2282164c8fd11ba) (ReplayFast.packedGroup 6 0xdc01e8039075a14ec7248fbf04c25ac4014802d0d1e4bfa3e3c4f70d924cdc08e45358caa14d23afc00f00060394a5480c88adf5844174875f0e72047a00cc0190add1ef600c9748875700641d54473803211ca3d8c01927711e7600c917a8f2700646134791803251d21ccc01907311e3e00c93e88f1b00649bb478b80324d921f9c01907e50b2e00c82ca80670064019408b8032022a3c0c6bf0d7a05ba120c7810482475c20891ce8483105412047819c2238342078e0a8efb13cc4e447799c7208dc8bc4641a262190441247778b6e1944a3c8cc926e91dd60f48a9b04121ab23b7c5210cb20b4440e46438c8a18f43218635255d1db62fa81e48ed74fdc0cc819320111d760a28499086615a23acc4350336116495d967a8bc701342f1440785f2101a00ac0e7002910f627d843c8c431ac431047578c924c9a3a0c03b2f3d1cce2d7970e8d4f1944acd421f8d6a087a2ddc67b0d4d161e2dd858680db013403641898d7e0622159c04705651c5632b96128de713fca5246e18c9e554a30bc6510c2d047e09f811e8a57065c295410587920412022c3fd00891b7606f881e80af012402b46cb8b8e5e1a353c4632875189632986248d4319e43ce46898ca25672320c6532b2518c632994ce8c5319a49df46178cd25a92307c03d2ca117f600c83e704264fa22f4c1fd2c45047e081811e806b10440068723015a001c009803484af095ca9945e381de19021dac19b027e040c24d83b5198d177e1f1835d06b629e22c2c70f0f2a0b4cabf8585064d0ca61aa83288b730d84787457780320eb423582cb07e602d4214456baed620248bb454b88ca131c13d431183e250e4188454389f2506229fd069086641c2295c04f00a213960c9818f1d3512fe8a48ec50866450a22ad421088a597caa5440d8afe28fa11fc23f22b6084c2e385ef07e25d0421180fb073600149b893910589102e08695b32895101e13e81f10ec901b61e7806c87c753d44d743b58e5e1ec406480130769091e0818246874b06540d5436f806e037c38a4359828a3112197c083010215e217bc66d0bba0ecc2ac854b0ad610e2158c4672cce18b4244427b8cbe122213bc3d107b249aa138c039006e363a122c5072a0108ae23184fb09ee56fa098ca35147a28c41f584510262290cac78a3a826328f42d984510bba04c440285fd0e0628fc2ac8a3a826328f42d9883b0dfe1c0c5208a3f0c9e1b14067c4f91329028e27b899480f74b7451940798cfe197c31840779f5e05d471c406d8076539202fc0932dba54a202dc1450261011611580d10145010e2e9826904de06dc0eb404180320144696403f85e6585201ac03d08220f44a2a401b8b2a168c138401980b601b400c803f0aa2006c4c78957019e25fc2a9898a803700644828035112e006c45b88cd007e154406782b12d42246201fc06d124e139400c88cd00b6177c49989050cae16c401a889706b20aa44184035803601dc03d806d059a016c02f8078803b3b8c8e58285231d006601a890b09ca0ac412284510b6623340208043008a1ac432b8019093a1b1400e841522fa0ba47de401d808200fc0218d9f05d237da00cc4510b6617ac03b80350032006c06b801d00f620ec41988050c0209ec61c976304ee0794769427b88a216cc00d801d00f609ec13f976303ca339a156c6572ef500d601a82ad12710b261b7882a856301b449342ad80da249c03e8245119a006c49688b70cae238418496b7123d090e17390f280fb19f4381933280f30d9cb83406d919a01ec03c806d06461a9c496824300f601f4295857684870ab448c801b116e007403d81e5123e23841848242855b010c02282c8848b016c499406d80b624cc036805b006a24e4482870107c501b632f803509ca24e403d86b1008a14fc02d87010cfa01b48ba85c90aa2246448f8897130614840e285e504360912121c1dd0f7906ce8e18e17047645b20acc4bf0da1049e0ac91f505d23e7a02dc6f300b503ce0ee85e28123049c7858f0d08623c2202dc09101e6016c00d807900ee01ec03e81b31186215c152857b0486573445c424380360a94460855f006a23143ee88bd007e13d49e285d31cc602a444741b3854a06cc2908b8d0b5e177c01a89930fba25cc35a887701e657349e2964112a6174c1a483ed048622aa0d9c0f3006a2184ae689390fba01ec03e805b054a15ec079801b00ee244c4828927059a13d42af93c523c6174c154889681e700d437f8938806b139401a81b3124e17a435982ad112e086c154805b1232006c03b807b059a010c46681c522da03cc8b2835710c103ce1a486cf01e50ab627280350366006c03b807b059a17a401f80430ba65c1c9b0826d0692240410c95a511c10aae1718f788483104c8e64035806a0a9449941c785a6546a079c05b0462006c01f8043008a342c46689190b7607140798def22ce0fa42058d4c836700d4499415985c206ca067c043008a5c5202fc01b00ee00fc021807b0baa0894166826c806b00fc02284250082011424384b9006a017c3ae8617038e1bcc15885db0086254c32787572a021544b34894680bf033c332865f0c9a00d41588041007e010c022848700be12e40ac879b0692071c120895311b21b2c96383a51155090633295010e82251a0e3c03f008a10940e34159856220e441987f5256a)) (q (ReplayFast.packedGroup 6 0x9c47378f331b1e3d7c4808f6c921703940778e6e8f5700e4183801505ce40f47468db309aa011c6784015860e00e46d78e892022104c02380150e2d1c9648287ab0fb21ce43928927121644746ee84d51d71249e8a88ec709aa37aa3d5c9050f563a1a492c2e305ce4032491c0471d31247e47e8e8a8ed71dac7839137031a417a2b1c3e50ae90e8e2089681006a1c8c2b187a90745247601c932e92373d7487d911503ea240a132c28504c924660a48147027e3fe248bc3d52a79243e7c491d9239a46bc487902891f7050c01a455d8ace158c2ae8bfc8753053409287390e4a23ec055808f1e3a3c2c74a8201075123ee72b8e45121e36ea44bcf671bca23ec44b8ffe8f07013c3c1491381ba2414027808a922347641ea91cc916b23dc6ca8d9b1b16369c6b88201007a0f5402488b4921f080445948a19142064c0c78e84921b243494f83cf250924361ec83cb251d242e1ec8201060d24260cb818f2059241e48380e701de3832483cddb01d6443a482c905120e03ac0728d76920f379406f8ec0920b039c07780e11b01240e88791151fee0f6418348ab9ffe066c8a447ab808e00e46d6900720063fe43d581491155240626a83d90092050c1008cf091fb06340c88ee091f700e475c8ec11d0e3b1c0a48049023e08041ec948891f3064473f48f7829a050479b48f5aa163dd476e48bb944a0dcc52148b1917622c473548e59d6e3fdc0cd911283df3dec7c18f8711ca07ba479c131146523c684290a91e96429c7f18f752c4123b651f855f147123a632a942c91cf38248e48f87221240948e280eb2cfd23967bd82851ce123865058aab15522ab43f08aa691bb1b1c32a950c91b30aa455848d79f2e387c77688972071175e0a18f468a6f14dc2eb4317829255bc18b48d59cda3d240c68f3091a7038c76048d187964a22058cdc3016241ea466cfcd252e4a6cb3f90728353051c0d444079f9a3db47a28f811f7203c420348c7808e3a4a1d2cdeb01d20e92099c10302650e9687c90071bd607dc11b952b060d01b679a8f431e7a39ac0368755074923161e78306872f519c1de8397091913c602484f09187401c8958ec71bd6038c11c8897811e225a460c195031a41fa45fc195031a3d0a45ec18d1b81101e0c78406917706340c98f3a91733a040478da6916f248c2ac892e916b06349d541ad828e049499481ac91670f5418348b1831e39da457c0c7156922b67b68307200d22ae4538722915322a445581ff03e2465a455c8a9231207d48d948a983e608040fe918e914f0804b95449f8ce6127a452c86b13691d5e16d8756905f078c0bd882e85f70c240ee82fa8c83148c2ac8640914729fc4d748a19fd2422c0c68ea8913f0dec551400f84fe003a44ecea11fbe066c848489b9b7210cc6b94899879a21ca1dac3cb08620ed244bd409015521ce21b8872912b225444b8e65081e393a44bc411082649e244ad2731cb2105494c4893ad1a10d42188f148ef30f4401a41b3836637f43bc4891816e022a144c1dd0a120ecc14447eda2a6061c6f647018e021fb2447c46309fe138243cc5250b9e16b243bc9c309e64b744e4462187de17743104875820e53b2144c0c50bd64ecc14487890b2223ca439c0df0769048e0a1810305c6048a000c40f07a203ac22c87c50f861ea439080012cad06de0db81d290e316942ce844690df28d452184fd146d0976125825d2c6521b601c953090d72c341848b8c90d33a8c842818d1fc5219e76090ff04fe443a430d07f05e6487a42fd0b91eae0b9c84c482d810e04a4416478381ee022a34dc69b1b3e03a47c4469b81d603c46c945e99bae43940c18f56890705342f4415782ae1e0a11dc33f05b605b211ac69b090608d411d8e128907120c6fd485d8cfe2f4242dd0ad21ba17ec877443d876610f242cc19d1fe9215eb1381e485f719d417d4855829205447e948539fe2063475841c7869a071a2c1c4f70b05214606d80d9005202040f2484f80fe0c62418c3090cde1a32416d4c5091120ae108820d04d1101e20396448ecb0ebc33284888b0b0d3c2c2437787da176c6b496a91091031e1bb8b83153d02863839414801f07c43b2872d018e003c00880a0904310d406647fb82a258b23ebc129005a074a3ddc037007a393470e86871c8d14ce1f69458883b14cc3fd885f09ee1eec48185bd083a1ee441d945711951eee42f87d7122e208427b87ba883b16f420e482190be0d6c46547d789ee1f5a29ac5b70a69207e0e785770909207632f84d10e0619f435447fb922224ac32f84d10a66247496e846728da4cb43fd885f121224341d9881d124a207ca398902903f13e42289280903b247449584d10cbe51b496e932d0ff614cc48689090766217c23392cd126e141ca39890309f24a2a3fcc09302d51f2601b803b1bea37e424c8dae85631c0c32f84d105624b7a3ddc03d0b9a19941d687c9245914ce48e8931125614cc383960b112914ce3838bc9006e00f41528925120616d4a0a89170a661fe43dd880912124b7442f94dd122117062e094dc8a6716bc2994809806e00f41f585b308a210623f8c5b308a24b4a24fc50b025a127c3f847698ed24b6a403c3b32d79200616894b480bf01fc02f47fb8cfe56c23f8c50b25c91f5e01d803d19b5107601b803d07da13cc20e4533807600f42a985328f93) (ReplayFast.packedGroup 6 0x5aac49e88f303a20eac45b852b1289007647294670726505c480894511c20f7400e8a33146e28e452082790c4125460c18dda928b24dc0d59151030637aa4a1c5af0ca2568ca8e48eb86f223aa49ec46728e60ffcbb249399266255c58748d991b22a22499cb5b08a22d3248fc665268200ca48ec6652ad5227e1b8889e923345948d582e71f09245e014809b2bb524462cc972291d32b745678ad111d22b4a487c5b10b5e2e02483c5f9272a157c576457d8c82489491f919b23de48f49188fa51df209f40a483cf0a9210dc01c80e30af9240e1ea83cf24cd23ee8ae8b5c91a71a743f548678c8224dc8a58867223644fc76082ab11a643fc01c8149079e15242be48e79202452a463d21323060b9c7e642439eba090c88242aba2923b0421b913e824f240409382ab22e521866038c0f17fd1e6e32b879a84cb43fc6f2912f04ca3b02320c04d0096011c76845659152109437f96670c8200342ae892d12ae23b450f8a23143a13cc94b455d8aba17ec2b2897710fe21ecb11464181da22a447d9315211a254402486408ea7401c20987528fd70f9c9d24641926a25244a885fb028637ac488913c874b21a41d2455b8b965ac2288c039007a00dc6cd450f8cca5aea098c0ed028e06bc3a787eb11ca14442fc8a410262286c51d887b142a28fc358893d0a1d144647388e48a1f218428886410a1d06ae48d80ed81da06aa13bc55b04ee4a0c1e492708747013446340ad92323ccc0a18f5e806b00d489c913f2276451c6f2911b1ffe0e3c20a81fd0286515201ac04d0092418a006c55d01da0e8c056800d006a46ba480c96b16f62dfa1eec8c107ba3caa3bcc9450ef2389a1eec1970322417201ac55d01da0f7401a48f98fb202c2473c91f0bf6240a3d5c1ed03d222a2015c0f70f060ae406980d9005602743d2c3c129091c96b1b93b5037e1e3422142718e4a09c23a9c49b0f4915762ae896e806b46b401a8e048acb02b41e8895e8abb05040a690210bf641021eec0ed074600321d4c5f90ae2585a1d2c5f912ba23ca18bc95d060f2274444428f828e243c1ee88cd126606bc3a887550e6a53fc79f8917128503b607689068357241c07880e91bc901b6473931f126e0e942fd8de522363ffc07483170aca0c1a00ac8cd028e06ac3a887210e6a0a3c05887530fb22402005c147120a15742ad89872d2601b400583a91271002e3d5801500162472036c06d117e23e200ac01529fe5494a7d49878aba0a3c3a9492f920a2614392914b22360804497498584e23d9a4c1c039007600dc6c8491f930603b448f8197031e41fa4c1d1e7205e06748e54981831e3eda1d2d0f9224244547b682e7074925fe8849113033a3fda4bdc92d129e25dc2fd8fe292f3282c1548a0891f74c7c48388fb220925de7f9819121d521a643489670bf624b24bac44507be2572484c0990891240e48488e691cb240c472488d8e4a2232481c90301da247c2fd92571f624954b3f9056923f498c7dc925f2cfe4172481d1350bf644ba473d31f126e443c4818dda91cb239c8e34241848228c448f88e48ac33b1c2b090069167234c45688b292e741cc0c792588ac3066489a4277879609da2adc5610aca156c5fe464188c619024abc95723f2415c17a919e92af255c81c82f12031255e17982f9232922ae4508956894718dc251488d91563b02092c125111a22fc73c49718b365d2a492c5f90ae224942ae912092df05040a6903892d7157c57a496991823bfa4b3c8c11d6506a60d487510e6a1f647f94945928a46b24b2c78d0b5925467fb85fb200d252688885fb22a104960d787510e6a1f644a881249217573c103932a856717ec1598e8091ef1f6447b41adad2621a446a8949121606b24b0c1951d09257e86885fb219925762f983f9889211141fc83c0927b03bc1ec93f88adf230476b8e811d3a3b2c2b78efe8ea7357c44585e3035623343a887532a821d6c93391a52c8645fa2f1c0ef03561d4c3aa87190bc609da496d0db03223faa446c03d01de24f2445c049125922262fc88f2910f10dc90348839116221c44688830d4e222247ac0ed11e925662fa822692af422c75081991fbd24de49b8f6692a7246c469c8d311e9246e456891a92a30b8c823964a929f063c0c890c89293064442f90ab035a3d5a485c2e71fc123de4858124828f051c47b491f923e23f40ca902c928f0e6c002826104ce094c2a096550b59231635d86eb0662192a456c8ad227e3ffc7b388c5229522b62fd88ac91a703c446949458bf648124a1cfbd0bf63f02488c03d0e321c8c20a9657002651521d1c0ad0092001c6d89029205e0e8c81340ad92862442006c14d0482429401e800d28aa1c8c0098945015a38324a2c14d006a371a47dcddb22163fdc98a88fb221d22ce7ae910b1fee22cc88a48ad915a0f2c8a2490381d6240a4a1c3d107b2474249fc1f9040245aa49ec3d127f124e68079183116645f249bcf5d0bf63db249ad1050bf6448218bd31f1ece43d4173831687bb40e47cb9213240645c41ee8e1e926705348078f771bee45f48c180490206039c1ea82012c110ea617383a892630dbc9f69520925f4c541838ffe925b01340259016924f06440c68d84924b07e410090f880a7014c102808a9217249480582e9206524064808f9f03f63dca480c1f904023de2138c90b1ed2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ba00bc0150a26133c2698063001608c435d85f901f65a2c126825f00a64e0ca948405293614ec201847d29b216b4b73888b094609dc0df951f04e24eb403981ed015a0fcc080809108ee005c7b691452a9244f2048c0ad04ee24042b78017802e03bc0708f1c802f357c38c871d0e2e23343e287610f4e1164048839d0c1e005c8c08fc729f648322b7d12b1eda06148a8447d81f654a4a4d80930d76168437488db08fa03fe3d7816c802b002c00a82652786134c05894d90a2609a42fc88d3080603fc9a2816e81ff099412593c3003611dc07f42658b32529a07fc269099e134caca80ff03ae0204a114125a2aa37ac8a591510ea6451207fc0ed04d2006c07f8265119a224400d851104e207b41068203015a1de444581250bc509c6420808a84cb24dc461911481631654bb0409f8596247a00ac5130016006c26784d300c608c435d85f92706005433285cf2d76505c2a093ad0446082c3c1891304ca5364124809f015a0e4c00e81af0e9e1d449f687210e6a09c42b788cd01621f647ed88b92c8e3a022b7d3ad015a1e0c35d816b02021ebc09086eb11620f76afc89a084e34e1cbce878a803b006c4c28271224a235c17188968037219c00d801d1b1e061c7b442658a26133c2698783275a100c2fc93830dfe1684376876d278615bc132963f127223cc4e6855907b90996b1f898504e22234132456f8ade219e433817b02ee05fc6d14867a24e05e40be8d968adf006c00e8f6309563da200ec1852bea379a00dcddf2bea3d8200ac0150036526c105801c8037144c26784d3002a082c4898783080617e49c18063001608c435d801b08ee15bca6c82492caa09dc9d680ad125e06bc46687510e421cd405887d9116a3f5cb308fc08adf16849e1801dab2a075a00dc4cf0bf24e0c00e40158806133c2fc93830a26134c005823100365c249e1824b29b2007423b886700a622441f086f9275a0ad449789050ade0052433c00b0a26133c2fc93832e124f0c125801d09a6006ca6c84030462219c448d363075d219e07b80dd08ee0f8437c93ad125e00544b48127135d0076480801d22563db40c08dea803b0074925817b1cc51a262af8559175d11de2fc84768a5724040a3d09321ce05e47ac40ad828e02b20d6c1ad212511de4fc89fc866b17ec19a440387be0f0a127c24f291900d60768035221d002e37f800a875322744769092874b057ca17433592ae28fc2ac8a20866317d4bb8421791522524433400b89a6133c289800b090211e423f821704b6099c13094870bf204a497e836712fa0424a8f8341118a15c42d283a908460e9210bc00b0bf2085a121c22128ed085e23f842508f2120428984d302524bf41b3802f004e0424b33834108061bb44629345183215c4afb8caa801716a410b800b04c2099c1b380630a26133c26985f90ae20cbc2bc86650a764bc405d95292cc611dc01388c5026e0a7a10bc4cf0016099c1e1826104b6018c28984d30d7612e41b3833108ee11f42a088c50a561ba42fa953b2a3e0cd49a382db042e04dc12188a111062244444452b84a65b9c4a343318016547c1308d5f040e099c12d8513099e134c25c83c304ee0cc409c8243028e21a444188f1111202dc04581ed10fe588a121c243211a17ec8494331899e0f0c1f0951f0a2617e466f80930df2168421180bb01ba0cc448088f32c7e0f72198c925126e239c49a89490292090c2fd913d228a103c3074243a21a44548898eb7048610dc295400b8b52002a125c5d5084d06b641b8fd7003b05e40be8da6801717e400e824b0dda1bac005868900c6133c26986bb06ce08941c18331027254ec21293a50a261aec2fc891110f215ec04080d904c6222446a883703591f1e2b888d30b9e244488183668d13133c9c1435190d223ca131c513060d002e12586ed06a2093c35d806304c616b426783c30a26002c375801d09a60d9c1c1833102724bcca9d88a9084a15844448869013a036a310c97711e51586076908d123625142fd96d686a3002c488851304961bb400e806309a617e41b3934526a204e448088f3062f25dc849400b899e0f0c12a824b0dd60074031851309a608c435d8367066200ac09c953b084a081c18b888911aa259c41b800a8497007426785f90496234c9c1835084970074125824f04aa133c1e1851309a617e41b3834105b64e3c9a3974f026e22a4aa588f312f642344bf85fb1289092e00e824b06a30d9c112974f0b2a09b214fc8ab11e5092e125801d0a26133c269836706820b6cba781372a9600ac13cc8ab111100761a484b9003a16542cc82630b9e17549e18cdf0bf21be42b8866707c20e6c4808561118e24cc3448b5508a22d1a00ec4cf0bf2337c00e88d3053d007600e820707c2109428984cf09a617e437c85a30bea0d44b1f802b120223cc1ee82788ac32b544748acc8a57241c57343518786081c136890b115253641a8943112020f744a24351911622a407682770a2224044a281472ba9007626785f9003a01a414fd38304da244419b93c302dd007666f847d08ee018c28984cf09a60d2435d85f906ce089419a953b0dd2027c2d694d9003a5ad449e802b121e240413c83dd132a28cc51b8a350f8e290213cd13522a237ac80391210ac23db40c18350803b0894a3380630bf2239413692f311520a7ca1880ff003a) (ReplayFast.packedGroup 6 0x1bfc126847f09a2144c24084b902620dac212815f0252009c016897d25fa005400e85450fae573cb41808101aa22ac19a824084a346fc88381912045093625c84d10dfe144c001836b003604c64e989d1138a271c09889cc849342347a881751ba1081e2cb85a5084507be77e8fe6828f5b5c2fd814683c70ccc1b441ad93460aa44d340ff8d7603fa0d5c91905d20b8c8b141318c9e5142007c2f5001d03b602483a281af064479540b59fc606448554035906e3d52015c82f03c65cfc7a4400d81aa0a7a001c003099e003423f80350f6a00aa00ec5f90ae2007204fc17d1b9500d60068003099e134c04f895d006a52141e0802f0251027e269800d0902000c37f84cf0d7601a41d2863f0dd602ca034c5270b4a1e92006c0030be6003403480b507e2508405b950311b501a60068003099e00aeb31895c801b000c00685d52e0100360018513049200342fc84d3099e134401a94850056025413496ad00d2173c287409584261e0a015c035290a12e404f801b005609a40e08477139602544e8409faa06081a01ac43f03de0992006d4a100061bfc26884cf09a6144c36d85f90972003431786eb07c2540ca4285ab2caa5ad4488833111a6074498288e50632222c454803513a206ac0988995139a15644b94035a1ee035c0cb8a3b147e28c452084f92b31003603186ff09a2133c00185f30bf200d4006406d93a2583c4d74035a7061f1a006c0032c72092403186ff09a2133c28985f30d7600d4a42824f04ba540c1e080ed040e00c466f83670b5252fc0f588a9035a01b4006855d051d00d6124804f099e134c0018513087e00d40158910806b0ff437f84cf0d76027cb2a836704aa03b4b1c84d106664cac2d4888b115200d42b0800d08ee1574466424992ea000a121c89d132908ee0bd8dd4842f36fc0ba8f40835b24040d640d7926e251406b85fb041b37940c1914683df5214222970904161e0a01ac51121ee5b5c0d685fb12063fac01a90b30322120a04fc063040e073c04f836705b654ea0efca3b0aa628e20e6cd9f02fa3f220d7c34d06b62cca0d4c17502f2394206bd11112a23d72061c2f3062902ce97e834106cd000e2688002815b119c1ff949b2bc102564a1866d0cd627b2005c24d04be16b2001c5f90006120423f800b0b9e081c97883e70af102461a883068017144c048800b000612040af966b08fe1aec2fc8571012a4bf4a8f8269015a0e9437592f304860cc406c9507003a1592056c5970b4e09ba04ac5f90ae2144c048800302be59ac24086bb09724bf41d4886911da220c00b8793015a144c001815f2cd617e42b8800b01224bf41d4886911da11fc04a84b90806435c0ef80c3016623b409285a12a7e1be40e08667128628e2061c0b704f102562fc842511e50246048951f0a26000c0af966b0bf2133cb39800b012203ec97e83a9049a12e448089771956220c04582b9012902ce05a88f2812b057c37f84810d760254056c6eb285d02561a18a0b121e285450d8a4105922892048c4cf0006057c04880f70f060ae4af780d6812317e426796730a26000c0af966b001612e4ac383a9003a11dc048408d804205aa00ec901002b005400e8e3702fe398a00ec17b02fa492a00acdeb2256061c8a84003803a133c06186650b9e002c2fc96bb075a000cb31824304dd000e0618665099e173c2fc96bb075a0074005801500060cbc46980bb012a09aa001c0c30cca133c2e785f92d760eb400a8cef09a6000c28994a10016088c00e96670d76150412881d101160c8c059839310f21bb43b682631156188419a88f0802b030c33280030a26528426785cf0bf25aec1d6801d072e002c00d826911a60054131886907b9007626780c30006144c269800b027219941cb85cf2cce018c11885f92d764e0c1d68541275a5a2c10580ad00361e0c489801d035e1d443908735011a233447c8f58811b17e4b4582310d7606a41248393011a02ac1ee892d124e226c4e241a98dda22ac1ee412591b602ea061c0030a26134c2fc84b90ae2014c23b9093027202464bb801680a717e42b8852a802f267c4ce899b13321a9c4d0401581da006c092897703523d62001c4cf09a6002c00a801700a653640018665072e173c33280930a26133c03186bb0bf25aec1d68cef2a52598c111809f01020374a83832f02021ebc05686eb17e2079c454809112a606bc3a88735024207bc4588335080d02462518091018605dc0bf81ef0bf63f22061c8a9018617ec2be4091894624dc0488185042d000e269800b0a260054a6c8017099e17e40e683ff2786526c1de83af2a7e54a4b31857104ee0374a83932b015a190445485e3056622cc00193f8839b134c0058513002a014ca6c8017099e018c11d80b708fa54fc20f951f04e201cc0f6820d040607341f98101056702b42fc84030ae209dc32085e308ee22cc47a81af119a58243aa8f8f05663f022f1c5f90ae215be48084a38ade128c0bb817f1fad128e92581791f5911f69a8816e8477002c00a80172a52598caca808103ae541c26785f9010215ec06e84d329b2144c201823b024f11dc056847d035e23343a7875127da1cd43ad88f71f5a3f6c7bc8e811f1e049c407964688fb445449288ac847724042fc80810af615bc44488c12ea225a2048d1070bf64492029c0930b46168437693c30476)) (q (ReplayFast.packedGroup 6 0x31e06397dd115d1a2644e88530322258232dc3f127b5191e6548195186519060fd820111524cac8b145618ac232221cbce5903063f3a1a8c351072e4f52310c10d29d901661e580588c035bcc75d45e38b6e23722d4c5032979169e072882086df011c1b745818a025dfa215c13f085504ce09f81328afb07f449f456f8b664b4a1acc04906b10c46025831080b303ac02c45658bb256d22b0cca9032e32622a9c5531d86065c0c890588abb06440ca8e988aa75c7c8a74547a1b210d475745458506038c0668731055d0f7e1ef83be8a831afca5d45379b5a060c799452bae264f6c2764069acce4b748e04063a53a551c8f44045808a018c0c180688a1f1fbc29844a38cca55f2223d129229e06147b5420d888e4a54730841124ed06a60d4820c891b218427c80178d12005a23ecbdf08fa140427e8bc488fb2f342838be488ef394c2fd8e62888f111c725840f1ca9111e209841524dd109e8aa91130bf645220e8c1d11239101e872909102fa375a1f9c9d507bb272427e89c684d7453c8a484131bd100361358f55001a3d22135c3dd04d605dc84743dd87ba3d840068fa887bb09ac85f43a9a1ca42440bc8f5684bb1e4c662420d9b3a05f47e14015802a09746e281831e9107360e6820d1ecd07360e6817502f2394a1d1d3530c0106ee01481bb0b010cd684790e503223fba15cc2b921290cbebd990e8802f2edc5d94003866a005c00180fd02be06c2046c08d0f79000e19a84d10006005c0af81b10bf20cbc97e885a860f0c1c9404397832a064474f4017866a1d8c00b428d91265a7cb46428985120a347b7428982f20a22198c1cf0a8d09be07280f11dc9005ea5080170bf21344001833104de505c1b485f9132a11dc8ac908303224aaa00bc163242e0cc42fc84d1000609bc0b18425282e552ca819421097201a40318045030617e40d8801708ee03d4797908303364aaa1b4d7b12e890246048970a86a340248ab819b1d910d3627c84f516350cc600183310a350ce607480eb23b50cc62688163000617e40d8921701ea0cbc0348063008a060c001897508060ce4a5083308673224c20989d680ef01dc89643358006146a0acc15906cd0cc648690751cb23f3c942929d10e63c7a18ad0f7062a3b0c0c88216862b0c540ca819102f239aa18ad6ef03065bc2183c4371e310bc64e182c988a2271215ccff5032243b205ac0b521090ace780912c835706ac48c429f852e5954223428f9de6063482041738cca173c0b9428d82fe3eba144c185225909e614c943084ef0b64019427186f60a22137c3e70af2083c39e426b830a0034844424d849a3d6a131c13f0292410a0d5c1ab1f060b847b8425d906e00540be8d8c849b42540bc90e88493060c0c28dca8487175413742418b2a38fa0f7c2f905ea48020f1d05f203e0bc482141d58cb61b520a3c14709f2051c27a8a66824f0a4c998411789020e92034ce171cd217ec72c40639f223f742fd8fce808b4a648f285fb255100d614c8856802b00d4847400d82f205fc7a74003801a005423c84810d76133c00186eb00d2191c1d24003801a0054ac3847f0006075421286ff09a2144c25c804506d2027c0934045801a17cc00a95870df218fc37f8340803b05ac08a92ca802b007400680030d7612e42fc851303aa134437f92dd00c605bc08b809902da044c0f786eb03c60e0c022953b28961994212808129a600520f7c01d001a000c96e8117013205b408985f302de014c37f9433088616ac1b5833e822f25d400640698d7601a432540458be61aec03192dd0f5e5654420816d0f1a242200ec6ff001a000c2fc801d0ae60b1c09c938f06d2144c0ea80450056045c1498243114607bc4ca41178ae60b1c09c85f30df225d4317863f0c7a013cb65828d022e1234a818724803b000c00681d50be60904001801d001a075428983690056228c4e98877217d0076001800d03aa17cc00e8241a842540c212401d801a018c26880030bf2007412082490cca15c2124c6eb0be61aec4ba804f06d6018cab88791091a192c29b833905b62592120d38f0be61aecba78975065e166c961401d800600340ea8513003a134425c812684770dac1a240159202005409341d5ac7a17cc224954f07fa02f2098c4131b69049e4e989cd10ee56644e840d787e2174421340919182035c74e405387fe4d8a007c143001d0036001800d00a60244b578093020e526c0b6409180a6057cb358003001a58f42688513024e17e425c80910262505c1d4890112ee005c861817f21cd049e029847f0902000c35d809112e2081c1d2863f0dd60d1c37f83688123014c0af966b00060034b1e85f909a202fca7996db0121014e02984d3001a08ec28994d9000646d406e80812a660904a4d963d0bf213442018131282e5654a8381d50ade049a029c2410dfe144c2fc84d10972014c098c8d30e79014ea0b8053026109062898003001a134405e80272d9202fcb6d96af2c7a17e4048c32f012108ee37f800306d5027e120823b013e42fa120d089211e061c6e2423b82fe08ea0a3ca4d09ee291a00ec1470491003626880030d7617e4126815f25fa04a408485130dfe0dac00e81c90dd60c6c006401d8a4a169c60c95f70ae20d144518d24801b093423f84d1084a144c0af8129004e25f497e85f9003a0cbc006401d8006) (ReplayFast.packedGroup 6 0x4d140eb483f942a28fc1848a1a8fdb1fb441f4991a4be496c34391fc876f0f2c1db947108b907be8d181ef20bd2636ae6898c92d325a4913498f8c2a556c309487788ce527a0d4c87703523d940c18de287cb527c1f2848691a30f641eb88d0931b198ca0a945e8d1f00a4016868f0175262e08387f88faf021c3eb498985960a8a0ddc1bb03c9255e04296b890cf2e345868a7303c228aa369c3d12e32117a240c48110cd010e36980428baf255c053426384c6175a4c3c67f0992532217cc2f92331261649e8acc930348ec21a8efa92ff42dc85781851e9925ee90e8fa1030638a246bc8d712f6061c0c28da892f738e40c18fae92ef23cc27b848b97262b741848b10818f0a7406342a3875a19942454221854608824b9c1751cb925c6262851c92df02a46ea496b9f2a060c70d441f88ca121499684ae8727107c1c949699c56060c7d149679f2638640c191f092cb3f540c08e6092a312c4a4c494392a2152a007c00f216d09261248f4e91b3250c7ce48b582a205247d342678b4a22d2129c25304ce16b231ac8d9171912c631786350961258644d83d92545003e7f78eaf2152003c84d495f953e4cec5584953a16e37240c18f4c844308844a9826c92af19a4b7a495192fa2172183c5d30ba25aba155c2ab060d1306260817f02f23ce2260d785209d0aae21884351e210a5614a82aa87ab1a1c26043d392a20f4c94983d524d91eee3dd841c92a30f5c4a84953a5e60a724a8c3d107b249d21e9c3d307b649c24a4c049008e3a3a0ddc1b5037524c65008930928f47c488b81791f25111e2239248928b131428b4943a23e05d4712493f96620c2457d493d969a0c24580493987ae3112161c2c316b524de340938a926b1c0c18d493382a20c460718310926308942e980b104ca16b2497c4670911249e922849920a124960ad942e909f0204427465982b64c8a0e2c659038923c620188f091cf239c5cb491f8382154468448318ca620c21a5ca7f06962b1a48ed73316e50936a7987470499246e1be8b06835f06bc563835515b9126e24a849b2099143e2d7850e8387070c5cb47ef88c61fba47ac8f515492466851925c92273e747128183243122e645c8f8c9217242c28084fd1785242e5e5850717c51d1e05e8747017d23e647c8501121313f45a84907a16e421c0be8dc89207421c85b81791e990c2e1858f9b223a05d4711430b861605e40be8d9491f35dfc5a948f7802a0ccc6b048f5969e0df458048f395a62c1c1848b7491e34f241e248e98cae2b6a473cab306fa2c42472c64f2ef5207e32f84d10a760eb440f436981d65b42154c2a915510cbe1b49587065d238637f85148b8b171438486d08ce3148c33845cd8e0e173246ed44f2e2d236e27a90a891af399492681811fb12356721926103063eea430c8611805234e2688516838f19a40e348c58a7651bc0e785388fb71c2c2e646fda6260f0a372c7030a29173626885148b2348dc9198497209115de0be856e8a7317542bb42dd8fea194c2d7855f05ba14e215dc2bb279a1f6c372966325e62442271c6fd267113862e688c4865b127441987df09ee138c27085910c560cb2466c3ef267a0472234c4692925231e331946c918b0eb433296b09187491c82a849724a11fc605483eb0fe121de0d4914090cf1afc1d2453389ea14ca313c3610c4d20fe71c887724991fde9e0883f09ad0b663fb80fb2d2e54a2144c43325d108b61448867249906fe11682d9037d2306a4d95290176025c27648bd808e24c2007c0e3001d0a161418285231922e6709818323c122de2cc85a10c1919062d5974e8afb15f4320917303ee46ca45ac6bd0b3216841fa96de9167422c0ce8fde8813023c204464183fe1902458d797096922be4808b7d2f462e32456c039006e365a455ca41146a28dc51894111429228eb7494ac864720ac19148a18b321684308489d8bde0fe2448c8912121226e1ed83d7252d225e0a2814b1e75224e86481931d6122464a78ff1111b065c7f4488b917e39fa444cde9117a3612441cf0520b606348994879a49244a40be8e348663173c198487782fa44b2439c63d090921a690c92a70d0e4a823f6c7ed02f605fc7324447888e05dc7ea48678512454c0bb8fd8906f0264b92801a86f30de441b46998d321a44325485788ce09ea429c0832f2920de58694b114e520be1e7927e882f105cae548218c9e52e22cdc59b0541203e328868a8fdf176c96a84e68f8f04b48dd8db50f7b05fc6df47b5a44e1ebe0be91228f4f2a141ab89ca869729fc1a58a7886f32cbc1bc8a3c8f27063478b478d8cbe51b23c1c5df13a62a2c1ab8adc811b041c046477987de502cb47476d9d8a066480247638b924dea3b0c5990b42184a3add0f7236a0ea210bc21720051d565c68b0d06122b62206ca1b081a28923a9c0a716522c1c0f08b74882b42447ab81751bad0bbe0028415081e3082044c59d0b2e022430641c5908e1dfc4248c2b038a4b04bcc82ee8ea33a7c13f901e8e9f41c40c792568e7b26047a14731965e15fc58642c396060c2456742bf8f1a112215ec2bd057e022a160c2c10586022a338c6b30ce251349db472580525dca38ed7930da10a5621a84311d7d0a2e14582950b591576761855d20f2063479247178bb6176453746d5a5ce09f41418ed88d4f432c75a81991fe9))) (q (q (ReplayFast.packedGroup 6 0x1432c481f800a249215dc0050575105e00284168d33001434c400b800a002a3b1c0050ec51a560028694851700141454117800a045a2a0c0050a81200600296de82e700140b940ff800a03fa127c005049d0e9600283a4831300140c447ef800a56e20e4c00503911e6600287988fcb00149b847d9800a4c2a3e8c00529851e8e00296aa88f7001423d475f800a59323aec0052aed1d6600295748e7b0014961472b800a210a37ec00523211b6600291028b5b00142d6464b800a192a369c5b12f11055e00286bf0cbe1abc0ab885c8c8f191c64445d9861220022d4c3b30b510d5628285d92702205c587432d86aa0cb2345c6690cea26f233bc3d709864ff43ec42bf8be60afa322c19d1ff1136e2f884da8b83246c555459781521702296c52d16f213fc5b644438886165a31dc1dd203d18ae5fb84ff17dd01ce31580728c671f9408e46238e0a147205ed6af017918664e889bf0afe26da306c2810dc5176628286690c9e4af49ae41378a1a2d4205ed663017a02fc344802700fe04da2d2ca0906ba29022ceca2914ca15fc50f459797e613fc5fd454994be13f4533452d87be21ba294c8f914ad149e385851c89bb566424a84de88af193cbbd88390fea20ec40285b12b321b842b296ed2e2e012c0f8845709b914961948b0c89e3237426fc66b079113760a889388907516c3f3447d8a6628c222fc00502ba50ba22ec88b2de1113622689f309fe27da226c5050a1627a2221c50517cd0f7e282850b16c10f262ec976c83ff07fcaec43b7938e141c4e2439fa6b228d21c9c50d26390aa61548a80871f42240c88fe6871b2244459894f11190d6633489f086271cf47b542fb8cd21a2a177c2ef05f6065c0cf8ea085f7224c84842ef85de422c0ca8ea885df224c89942d58a160dfc5824281932a0dfc4db42638a1a142c4ee425d94820d6c50a422789fa1fba104c5d5103d081e95686fc81130b440444061882601820c5c30304c5025e04b839282a71c1c4c3414d89e64d3c9cd861907da188c0c584de819b125c1ac40b9922e089a044c37d05f50026004875e80e719dc3e8406181d61d6202ac0e50eb9005e1e684f08003060c0004005802e00141cd8206802f018400b80050b3a165c05c851300aa1834294814c80c302e400b85131acd01564cf85250ae2005c28983e70111005e00b80050736081c030805500e633bc1774073933e14944aa894d0aaa252a02ac04f00aa21c4002839b040e267c0398d531882103c16a894080c3005c027805510e2014431d86451ac61cac155952312b5005e03086330b8a267c29280b9002e22bc4cf85250ae200141cd82070b3a169412e8cc51aa6054c2168443062603320a9c52707be0014207899f0a4a15c46b58d4908622d0a00bc0050736081c4cf85250c6617142b885970db2353c6b18d65002e10446129663187a113421a815305025f020a9c99f0a4a2f4c5eb855917a905364cf80172d7d018605c852708ba0182066c0050736577c6a98d6b1906103cb8d4061829a0334002839b040e267c2ce85a50a4a01846628cbd1976103c2218cc308622e7c5ce85551745005e4cf8525002e2ec44b18bb480c3053406680050736081c05c859d0b4a191429285970a4e18cc030851b09d2110c262976509a6133c10485f90e0a18449ec82bd02a65f341c6840f09050e362d2859d088600141cd95df040e14941c68d53073e33521c6c00508be1f143d4839d071a0e3c6a4420980c2001410482ef081e280c64f42098b4a1674221864509d200141cd95df040e267c29282091aa6354400b8ba9174213ec5d64209933e00142928209002e35246b5838f2cb25cb41ce439f8a5a4a445d7438d82a6169432284e9000a0e6c292838d1a8e25b49f08baa871b169432284e9133e00141c786d3073e336423e84310aaa0eda104c99f000a1494207845f17622ed43e289630f5255646a4414d819a00141cd82070172267c01e859d0b4a191429285972fb615c41f38613134a17e4382964f2f52054c0f6820909d2053465e8cc3195e0f44207845f00961f143d18719133a0c4c2218cbb071e10c41c684fd1735053605c852708ba267c05c83e72f5208240f6859d0a4a15c42cb97db0c261c140a9964f0bf226940668005007a16941e4844309ba13142a4840f08be1f143d48719073a05341c78d0e8a93169432284e9090723e46a840cd8172149c66080610906146c066845d898a50ca066cd630b4a35940028d4f07a216742cb8d4508860e3c21889b30bf21c14308845d076e054c3e287c10a921e8c9f68ced071a5f34614850b04ea033461e49b39a9e10c46b289b3133e1314001870c936700141c7899f0a4a2e341db855517a9120e0028d4f07a201844cf803d0b3a14942cb97db0ae20f9c3098cff0bf21c14b2797a902a634540f682091ac60534676804b090614342cf445f881e117a294c40f1aa90f2600283c907a2350225bc677096d0a062928529050126a600189ce934b018465e80f1196126864e489cd132a271c3f089c4933f134405c47698bee1da23d7c3070db1154e08687f880eb154c6f087af1c5501ce03a80732f5126764ce8cb3028631aa4cec141029a31ba301c5ed131d162e1f6858a85f3180cb4441e383c60bcc17c42cb859612224cdd09503263ad24ccc9791479264e058826904ca) (ReplayFast.packedGroup 6 0x8416542098042082215ec02105790b0601082c08a73008429c45fd80421a5a239c0210bf900660108018875700841d54399804211ca16cc0210f6102ee010879c81170084b1d407180421e42037c02107310146010878e809f00843c54033804200ca011c08b0043220401082d90a2d008605d949b00e201bc0118021009e01440b681b10d1102ee05d82d980e201bc0d840bb80a2013c344884105b221940108051009e01bc05d83148ea313e4155470183323fc236bd14d12e63f4a368c1911d791a961eb859e8747176c1d14655a54a1dc4946462b8ce6208a303c12d0ea1147627992ec84ef5534a4c8487095a199414b4113822609dc0b542ab85565b021a9d0871fca064485c4327abe6147210ec21d06a61fdc19344f195a22c141848b68878b1df44e141598b020ffc27883072ea60f143098b6b11f6181c0018b8f259a5c44317831b09160562303c6070a31184e27684eb0b425e02303c45b06ce126a0acc58102b247b2278d2dd0e062b749f88b930ca6122c5c484f1076223ec262971c8b0306bc2c089d28bff54d434c4581835e16042fb418b8a1a179c062818a8bef06bc4d745f188065544352436988220da22e9c4af09624cb4a3045d196fe2b541848b088b8307f410085fe865727544e4832b137d129e04c860088b30b1c0094177a12243040bb817b1eae375c4be83b58eb21a2217cc2f9094e52821cec62f10e50ce61eb9564825f17045bc40138a3604bc8ef84c5002640c422d90ac84df052c25e40c9821a522a009c51b215a476c00991d306723b9413780c9073a3e448f48515076a47542629466873b004c8e9847f0a29032619c801323a603242224339a3b6341407a87592382385c2168af706723e4409f8103073a47541e591e50243104c0c184592e6e04821cec01323a6032696295028027174c7c891db1a0a17c400987591c2e00048f24013a3b617c42e883d11dca09bc22c87c50f821ea49f6839d002603240cd91e88be310b48e08ee5086a47a22e9d1e923b617441e885ad1dca09bc0cd84352cdd174620284112d0e385a2d6c107013201a40b64581869e26fa2bec2e3135d10ce2be8ef1242210cc905457d8afa3bac2188eec8afb10d44434577924e300229fc53f1d3513863c9906c89534da456f934b142a2b4428192d92826195456d870115a9127603188e0884f17c415e8612884756ac4e9440791760dfc1b88b3487e708e40c095a0875317dc9964131a09604c4827432f8ebe4bd2189c12d11b90c1e2f9978125950be63ae93f485e35034135c0030a3109862648002849b43f4767818d202904161e58411095204120edc75d0275062e21d87bf2995036ea3b85ad01b502f633f865f08ca192a046d66702e2023449740ad8b7e127203dc90905f229ca031c0ad0cc601ec36885d32b9a505415284cf09a6134426280bd065e485c0d8806301020374a8380f510a622540ed81bd0afa11fc1d7829712f6260c0178053051a2434ae090dd10b6062c2cf40bd8ba60c1c1264063815a198c03d86d10ba65734a0a82a509a61344262832f242e06c499c808101ea214c0ed95ff00c614a40018bad1492140c5d0406380c6461c54740ad854a13144d4866300f61b442cc9415054a134426284b9278627541f989cf13a254044e5407b80f61bfc15284d1098a12e405e80ac848b0fbc11341d986b227cc3368a06817b01ec37f8513054a134c26884c52936119c27586d725ba536430c83f72d5e0ccc4e7899513860bc4315874f04d502b64e489cf13a227544e383f3044e54041f483ed13964e344e1407b8dfe134405386ff0a260a9426984d1098a01ec0ec807b017a1bfc2898663054a133c26884c508ce13ac9e186d725ba0b642cc80ad026e43dcb57952904c2020495f407b898a091442184c5048a1bfc03d852c85b3119cac384ea848b134451f80bd048a144c33182a5097228f45188a370bb65404bb593c325ba28e4424859907d228cc3dc880508a24a542bb9148817b091437f8513054a134c26884c51282526c29480bd146d091637f82d91486131415285130dfe0b641898245080e174426c89410b020ea423f842307d2089c51e4407948628c427e84f521c9091618982d909b21bfc15284d1097205bcaca83f7080e5abc4a084e11466290c51c8a3f048a28f2203c4c50a261bfc26c84d30a5a101a189c2d9098a28d216cc4d90dfe144c15284d309a213140ecc52d017b198c35c84070eb221c40b782d92b2a1ff443a94d90f5e0ccc1fb86070eb6157418980bd075a541c429817903b2109c7e28ad890e321c41d4494d830e05fcb774407880e4bf487b49418d72131406b87591281252e0ad815512a125061f88455089257fc98992f72db1249e24c8497241524961c6945d05dd21be32795bc8a5b14b4437491b8f0e2372315c3b713a90be617c862a92130be44848a5a922f13fc2848bca9213142c27e8a6285f314142858be2826f04dc17c458194ae160448446d98b921b6247cc34f15f522ce5988b2f165a2c8c459856491bb19bca6b45ad813a16b2459cb2508a22cba2c8d39f134d06260c4838a8937164424d8926912719f4987489188ca5cea446ca3b14360774505488b89fe43b2438d5d10d1104de28581369087141c51a42f996da14245af4005800a0be2129c00504a5120600284808cb3)) (q (ReplayFast.packedGroup 6 0x41ec04292fd1e82052483783d90e820394b008e988003004403b80650002491c1db905508523ebc081813f11865d0c47740779a4e1d640088e3901d64902008c001076e230c0088001248e0edc82a84291f5e040c07781b3045a07b49b5807704e60aca03bc077076e07c2116c0ef0002491c1db905508523ebc09f8039009231120f8c3652e8506ce0778001248e0edc82a84291f5e04fc01c8049188a47dc0009247076e41542148faf027e12f43e987d50e7e1cd409983052af103be00080ef248d00460088001248e0edc82a84291f5e040cb1480ef87ae4902008c001076e230a000c011000244b407783b720aa10a47d781032c3e0004214822c802312ec000c3b720aa10a47d7813f0072012469381632482494492685652e86067407a90c5245657143ac91c1056a0a6471c88d7085a004c8ce80eb082600040f896d1245e0f2c1ec923924a6557ca2291f722f206cc0084565932a058c21492f911ad01de2148d270eb201da25dd12d076e41540c8925088bf526c5a2443b932a297c27b84f9168a526c52c44298852431221cc0f9118221d2214c62d0a350ede21483b72c7e43121dbc3b712e110a61db8518879f1314a5043b7819243121d1c81901024c1a077c0ef248109de232827685ef060c164cfb71e76066c73b4241a45241140cd8ef6844702946f087b483ff47fc0cd8ee883a34324754819b1fd106de4be854a835b06b44e7418ba82e083c1d685cb03a6573c0db8029005a062c094807f0ae64bd412084290cb60a820c5c063090d019e4e2806705ce062c4e9845f13a9062e03389d305ee2744236856503160744422870f0bbe4ae20e8c9c5076e344a0c5c565138a17742d9846d03160edc67b418b869208c42b28669138a0fac2ee82c90b6611b41db8d130746212442382a70f721efc40287f5101210e421d87330da601341e780e30aa215640e8834f044627ac4dc8831132a12ec0c581fe844719942e7856f014a56b459641d1880a26ac4d881e10cca173c0e88223135a15bc05289928acb0b9c4ea43c98a1a14244f942f785ce275417b84050791117e9b489c88793134420f42f780ce0edc4e982c9138a0bdc33383eb0bba4e6c42487bf0872162c4e342f7938e4da4268865f26b259c442488050da6154435589f50d7a117c42b42e785ce09c613086e480e709c40968509076601ca173c2c9138a019c4e6840513a627442b2866b05ce0f142c5846d138d0b9e2d9855907922044ac6411f8dfe5902033c6630b9a27141f582c913a2019c08f86ff0e3a273417b89c6823f0b244e285cd00ce047c3ee89c8823f13ec4e386ff0e39019e4ea80670a1a2652033c9d113aa16cc6898849100a57e4bc44011809207e4173886d023e019c39c80110f65164e2f987e48b1727141d989cc88d3145c18e8424883f11942e9897d04ed0916b5381d683b713fc9dd41538ee2076a050c06307ee198c175815323260284b4b8bc908d22fa41a4858b2712107c1e084550489162e1fb82eb02a60284b4b866306922fa45e486b9103e0c7431f80d7083e09162948245107e42e2050d19307ee198c2e280630d72028440f815b025218fc31e839d036200bc01692c9010226341d781d30d9e1c1c95f40a187ee53cc8c982eb00c612d49c488b100e2172c05083492b06107c1228995107e254a0a9c6630b8a018cbda815328c2252c4be831d0252174c0d884af005a035c04080f5052e57fcb5c42eb909e4c1a122c6630b8a029c2c582450502273c4d189af136e3b34329830905a25614423862905d6272a2c5cb732f2223cc5698a83160e3b34312865305a2211c5b7862905d71dfc2e585512d9a0baa122c0a70bae0c6c33185c52d8e018c282824529e6164c1bf858b159a24f485c458b89ea162a2c9cb0114fa13d44b742458a0a0c6c0d3840521b642ac85c90e101e21d540fe815107ae164c47188df188a0914b68459382a20c248dd88cf1196311220fc66325920d241fb85c52d8e069c0318b8d15b628fc58789d115122dd416886350bae029c2ed837f0a0a1b9c426884516d24d9c23297b50b2607144be841f169a509c5bf46358b8a2fa49c78b4d0c6a236a3bec31b132a20fc4818747120d1dc6a50897d2a9916ee4b29248860f0c1c20286ff0e061c143af8b3116662c9c4df864f09f2289417f8b2925ba22ca183c5f5283e0c1c2dd8b328d8315542ac8b3c8b771dc42488405144a2bec4df812d02721f740b78b2909ea3fba183cb310d821df42dd830716491df63b8877d085a124459683b3251a0f0c20195512a124bea3bec7710a1228922ddc7710b762bf45a08a2d1676501c3f187cf0de612e459d816f0ef916ee3b88b290f1605bc2dd478b96521dc432782ff14491df62488519144a2beca7884ff025a3fc22ddc49115fe2704517812d09ea13fc2dd8ff1097253c428c4771a83a2c9a09cd5d1294204ec09c86430912121c017808729391d7e23284c50d024e9c13b439588ce131413b897d07291d7627b888e8ce3118c27e8670817705a405d4447888e117437dc1850c01071e4cb81c7149d12d603184b4838f285c5258a27038e2832277c5f90ae22404048421596e6141451e4041842a01020eac6fb03a9044e1eb83db2505007e2778169003e008601081128eb7008446244278042109a15fc021057d1a5e01089888597) (ReplayFast.packedGroup 6 0xdb435f815d01ce05920fdc55d129a18020b2d387059226549e196a703ae0204a25969309de22920aec0b10de202ac112975d037609a4ad6824301fa0d14029882b02ca54240ae83af090d06ee058977683735bc445f8e6b03221172092c69d0ac6121a07ec6f106760b6ca9a81b9041e021409a844b025200ac4ca89af06a60c5c381890110d502aeba694808077572439240118c8e05da005c4430a9229d2002cc13000a002c15a82e8800b0014005cc1302d2059cae483ff00650016609904f015600147a0800b2a6636fc0c0899505c62e542ae400b81560014609904f18fa0494801921701fa0584171835f1b7e097c133800b051600ec0084125800a105a01dc60520f900160558c13067a05a48278c7d0c5a400c0dd835f1b7e54cc07d825f04ce0a2c002801181f60044166400584ae404401d953318fa03ec74c840f0bf21d8c002906f024a41ec23f932d03f641dc58990668377304c316831081c703144e240ab878e06ec81580e3015506ee2048f412056304c19e8e99209e105c80181bb1b7e09a4ad680b103025d5c13f4417834e13041884409982618b418883c7a09e304c1af8dbf078e400c260949b2a5201fc97e43c78c5a46dc0dd8f4085d3304c8278c7d0eb236fc174835f830205ec7a0862d20050ba6827902b18fa1d646df8239134609949e142e3a07a413c2be8f4081c7413c11c80e31b7d09fe4d3930504fd038e60991b7132a58f42ae40aba09e3a648158325182605a4055900305c6268c98684c08157038c31696851e8236fc0c0808f081202ac80d87270f3e0d7c17495cf20210b8e6098169209e40f41e3862d2d0a3d046df82e3030226ba1e3d0031346304c827817b1b7e526cb5743118aba265213fc27f203506ee8158e9901c6103c01c823101f22e1c81e814903fa155c1e395d9062209d40dd901a878f0f1c2fe907707ae41ba074c0e90506567c0574411968a14245d341ff83fe40d2203c4071435006629384110e16058400c8b950c291046293870b01fa18540b09568881f012449143c59b6a38b424c8e30829f053c9e8432f878a274a177c2ef132902fe05f8421065d0f567e58f8d1f3a36947e9869b07ae07f401b96d087a3526c4e443cb9376278c4f789fb0ae204b44ff896320d5007e00f872a876f0fd49c643a393b6019c5024369a7ce214a19cca37160e04b45b043359b9a103c6e8432380c61452187c2c7035a004a182c30501c61e82182cedb01d235f2179d1a1239209fc78242e18b7a0fb428e41ef82c207ba154c2a916cd0416075810485bb04ac2bb42c991ee006a159c609082d0a460078eae8177194c39d404f809e02ea139c1631295092635f893082270f34089424782a20f52116c7ad05b90846007854683e31ad4466415d82ba0c8a0f7c163298d078e0f181ee83db07b41bf8371159507b65098373143106ce23985148283092485f413f84820b240c081179c8235fc0cd8db681df175435d954f0eb25c02007c00f194a1d62073c1c90a2d00d626285d2801f003c259803480ef0a4499840359baa423c073809f001e25f47f78037006a009ca1b8129216e057c86f807703e607e40fe909b212e1fcc85440359baa423c073800f12fa3fbc01b8035286e04a485b807f02be034c86f807703e607f484d8291215101de86c814100920f5c03b8c44806b003c08581011baa423c073897d21ca0cd427580ef21d2003c23f897d1fde423c0a08049006a433c6ea8037098a436421283d108220da452384fb148900d60078ca5022e1a4c23f90cf02be04240858dd503da436421284111496285c267830f004600d448340ef866a43947f7908f0282437c24b93d300b5029639f8338806b1a54a83400f802a03d40d880151eaa3754077816112a6060485f80a5006a003a077c01502c6437c0aa80771fdd00d604281fd03e607e410090a92136425c873962f0069029607590d8801f04f400a81551fde3d546ea800f0206058c86f80370e6e0f5c86c403584aa51a4b5996fb0b8a114a007c119014a00d400740df81ea3072007c1f10232029400a8eaf001e0e8c7f7822d027e003c75780df008e07c43968743105203bc03b90de81df046405280150072436498380fd2a0e42a435180ef2e56439a007c0a50232254c00a800f183a3fbc75781f10362058c86f81b30e5a09ca0d9c2f52136037c02381f100721d0ca9c8829048e06ca007c0a50232254c0a480151d5e037c02381f1007203f485490d901de084484d800f04fe53c436e84910e5a081438c90df0796129486942118232029407790d902923abc06f804703e200e4139872d27da1c6445382112cda0f2c8738fef21be434c252931a84e73abc116d67b0a8e4392108c14901be011c0f880390e861c644538829079606ce0d990e68417213c0d841f184163abc06f81f0841704640528035802a03d422581b1260e05544a98fef05ea0bcc84d8035218d07c608c80a5002a3abc0f890df0bd2066c2a38fef074653c42528953098e111416141f1823202947578047002a07c4102806580ca3fba102c119014a00540a5803902aa0e8c90b895321b242a40fe893883e3124409694f11fdd01960328eae8367434c248931a81df00540fe81f712a6203484b4077892e4392032c19b21c9004610590110462081480d8211207a096c82782e10426)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c0cf827714664ef450540c7808a010c0d880f52326112c045820b242e031c108813f12a60b0c28997132bfe5c0413b852c827f144c02281b101ea464c225921712fa04a4017802d2cce049422283c1096251841c3838b03ce08a41d482a0824b174c29440c78a2603d48c9862d00a6520c063842d05560ef4092858f02ba2602092d7ad0e19031e0638f9b1c4606044b340c780a603740e080c70bf2163c0ae88ad024a48ec77d924303fa011c35240c78e1a3c3c2438061ad2e0eba022c043036203d406e91930896022c1059217008a144c37f870500c218b409f8165040a337c06385ba840b18b4289919308961bfc382816512b215e4110820502ba3bec10a9226848710b41df82aa844322e44348f2512320a0c55842058a261c148c9844b0dfe18b40b285790442070410242219c22396c73184772bd108161028f19042a4952102c0370dfe0dac118870512c2081410a8edf1e4e07f42fd8929056d08560cf883e840b497c4c88c09238d05964898f9b241e3bbc71192152362072c21a814b07ae337c4ac91fd0af2067c141921b1422283c2b388bc827f011403080530c5a1bfc2898043036203d48c9844b0116082c90b813f020218b40e58cdf00a6464caa680c90df224dc0b241cb82ba259a0b2c5f32a960f0421984aa827f014c084c9770203526c43b40c78c5a464c0638467022a565415f80b0818f014ca4f954f28e602c2030c0450e0a1bfc2898043036203d406e91930896022c1059217018e25f40948937005e0414084813f020225f40308dd11aea374c6d583d703362bc2030c97d01ba00dc0308fe31d0a3fb47f581fd008e10d40a884132da501860b2849700c210ec0cd8eaa82cb3ab40a1c19b107d01862098143009200dc06e849707ae24e45a2806104020da4759413f80ae43846eb90db21563fc40a8803708260f5c0fe801702175b441d090d4821342e485a80f521660f5c7528dc900c23f92082d0b712fa019441f40c792a6122c41f80c321be0a44032804729e23d546ea84910409030e27b966711e5011602181b101ea464c225808b0416485c30180b30a2a0114316897d00c6184c49b847f0006100c2128755086612ac85b40b3a81a2572022d193242e010c22586030af2022c022820b0eaa25ea021c20b103a1a140d880f501ba464c225808b0416485c26880c30c5a25f40948109021600bc01680430396196405e9653083a079c07685cd06ce0dac0598225071605943b4826d2cce14a40eb93e7018e1a64454810509564864950889b02a21c6a082ccf508660544089871a818f1ab429e927b1cce4a741468655020a4a32021c02d28fe0e1c02181e7018e42f2021c1af06961c1c02140c389a206c407a80dd2326112c045820b242e030c09f838b04ea1454383815d12ce22b40a081c3024a22d406481fd1292085411d82211f4e060c718422187ae088211dce2f03063e92110c6850e3508569218efb1c6648ec0dac3d7086a22f209fc5150e0e05740a081c300a603244b4813f2b92013c10a4125824a46f209fc16f2e5e04fc203415d8f0602440d740c389a21a140d880f501ba464c225808b0416485c0da823b06ce0dac2f488b91226337c06481fd10aa088402b891911ce057495092951faa41e41eb80390185057627c84f711ea0574097423b8e0e298425a41b589a206c407a91930896022c90b85150e0e0d9c1b581b510ae014c2a58529078211120dac1b5042b152c29641b5844a13b41ff84eb08ea20d42d0840112220e2c15081b50065070e2dd8fab030638d209fc13f05aa067c0ce81c31d1d07060a881491fa106eeab0824b047505962ca859a82bb552c3d1413ba4ba066c78141259c0e060c7c2401d82de470404c801c81f3089408d83450c7e024407c81b102c61afc31b86fd2711046e04880f91182024407c81b102c65a1c112965d0872024caca8697024902c641f82c30a0623ca048c0b109a20242058c51705d6145c112975d0236024413495ad016104962258244816304ec10780b1024a18b4038413bab025c9c13d862d0689046e048822504d25d74ad686ad041e464c2ba40fd932a097400040b1841e1afc2ff40ab9722133410a4091ab5a0894bae80ab0ae2024412480b1115e1c3491140b184d256b4112975d0ae202440e0824900da1c34457848b0ba239a40008187023502ae4159495044a5d74048882b04921c341934091844a5d7413280b12b5a02ac07e863f0c7a19f434086eb068a02449c395c50a2a000c4ba84e9115e2d9c5ac8a3d16e61f845c2409181fa19f405880ab0dd602444158326812303f4112863f068a1a049be867d04d24e1c982975d04ca56b4048944b0276020401889928277512ca1880830f4902462b888af012220fc446919681fb02c405582252eba09a4ad6826501fa0d140ae93cf021a04ec04293b12d4e264a0aec0b10de2092405582252eba06ec13495ad04ca090c07e834500a64e1c982823102ba144cae29193089611242bd83af292a0efc2378165132a0f2c033c067138505963dd83d302ca095c430848d09ee13e49e18bac84af095c927923f20a638dc0308efe84af061c7138e5f1c2a380c4998d8682cb0aac0b28b5c848f0c1424d91f12486091c925416596062d545ab8b5b0e262a9a0aec0b101560894bae81bb04d256b413280fd068a) (ReplayFast.packedGroup 6 0x28540478a3f0bf2286cac28579269228e2057c5db00d228dc299822714620fbc06b8a32811f01a4083816d013256540b789950d7217e404780bd146a031c333867d0e2e290c2968a1b015e52441b092fd141202142b981e7053a282c4bc888d06fa4b8a063c6b9017a28d403481072a4e05bc4ca8a37018e5a5c19f81d514620db452184f50c55031e034816f0cc61ae43258627141211ec08c959506924c34ac08a150ab6286c2a88a3905a2161a057c069146e5a5c23e408f8cc618fc98687070d5101a60178069011e09c451e406988da28fc01787dd1482193c0478a3d25ba28cc2339473146211442d983ff146a19b400196670bba145c03480af0cca28543168a3911da0f9428786391f9902bea3694670ea22652047c02f09c6290496e8a3329364f0c518846d146a1c1428a8a3b1436134c2678061141603cc3ff89950e1e5e9450a40618e0a1664213405b84ba2652017c061011e119c268827b005e016c52092dd146628f4521899512fa5cbc51a9359108a1c3c38a8a14811f00bc02d870d01f901861a4802f147a016c52085b125ba28cc52185db08ce018451f8cf70a0e51cc0228a3480c30d240178a3d00b6290496e8a331486119c268827b132a25f4b978a3526b2211438784d7293613e4518405b8b9a103433192dd1466290c0178a3d0c4e265450485b5293628c4054845107d6018c463839b08321edc95a846d073d00be0178055854a2902017c02f25ba10143ed8a3f0c9e290c5198045146a033c99a4045898a107a017d49b146100961c494f91a360a4c2e48798801300241918025001206c48c9844b0116082c90b802e80872e4c27c8b4c805f25ec017801301ea06f406e804500863cb4047803703fa235c1b58cdf0462235414182af01d21dcc9f680cb00aa104c1cb405583fa3f6494c8149089e5762021c0f5008a015466f80431d06060c794404380aa0dac02183972531010e1188013086a23540fe8042808b004c72c8d891cce10d4022805582ba0002022c1fd06d6337c1188e430087067c2a2402f9eb637640c190e8804b0024021820b0c5a009441f90ba804b00244be862d036203d47fa8eb5033643b2004c1b101ea00bc004862d12fa04fc012803f83a206740cf8e84804b06c407a80450a2600bc004897d0c5a599c09295ff2326112c0459701027e016c0219217028e028495983630b12071c27a859c801300bc02d8045008606c407a91930896022c1058009004a367c70f8d81030a374411d9483042a38ea012c18703063e947a88e7b1f2e520c10a8fb0801300bc02d8513008a06c407a80dd2326112c045820b242e00fc21a8009030e060c209805512a63e644b3802529061f044b593ed033e59ea02ac43500aa3d4c7d38f8b29063ecc141819f1466282c9de8a3080ab00dc21a804702a20f5c01296d10f8607f40f981f90e423dec7b880af0462573a004c02f242e082c8c9844b011606c406e80f5008a016c01f851300aa36546c68da102a2364c0fe804700a6002424889390a2221ec0cf8d99290622b40ae8f0f00c100261eb8435008e53646c5819b092e002444293ae80ab485c10591930896022c0d880dd01ea011402d802f007e144c0c2805512a6259c7028e2129060f5c4b58283033e169c39693ef04de124424b94d91b65015602d8039005e485c10591930896022c0d880dd01ea011401f8435008e144c0a480551b8e374c0fe83d7188a0334b688491092a36ac20283351b9e57041c881110ec9015690b91930896022c2898055040207f40f981f91bfe38546f7969d090d0156029814900b6061401c802f242e082c8c9844b011606c406e80f50086011401f80470a260154a6c80c707ae31140668495078236e2063c513028636f202ac435008e124449c8e311c1e520c0b28e3c807f144c8c9803f1af635c46c18d79007205241eb81fd1aea03340298d7308b6124449c893b10fe14140808914807f144c01b8183082639b473e8e731ce205440fe83d7019a39ac22d8491127215a449d850d10fd00be02d8513008a06c407a80dd2326112c045820b242e00bc02a803f1b0a060c73f40559f96060c72a403f808e244c45c81fd10aa17a402a8da51cba00e40c283d72cda070c622873f2906124448c94d91b82066401f4055808e244c45c81fd0bd2014c42a80370306104c7e983d5085a21f41de8491127100be02d8513036203d406e91930896022c10592170c5a25f409490db1d6242e40178dd700ae00dc85590e103fa05441eb8c450922015c01b841321c23fc402a815107ae042a02dc0450362464c225808b0416485c02d9219018e18b487240c7a52a144c95083d702a239848f081fd01ea3c941b793ed0bd216eca41891905061b740cc80c920f1016e2898045008606c407a80dd0416485c06381050c5a016c064818080b7485c10591930896022c0d880dd01ea010c0228513018e0414316805b0192124410281b5107e3e6c9078e23236220a43a2872f1dde10d41419520836b40f48158dbf1d3241bc83b81c103fa0a0c0da405ba9b2060402d8205833e067474c405b907e3e6c9078eef1c46485481e84352cf6040c24b92d100b506062078fb520b2496c8fe8f0324aa225c8e380390206066c24b83d703fa4eba082c211020a0604b89852c8303599c2944105820a0a4485490c702cb)) (q (ReplayFast.packedGroup 6 0x508cb4c948f059a07a4058895f00d20bca04bc97d002a1aec04b83470c6e192417c8488812f021c00a86bb0b461be431782f90a2d021e00a80710dfe1c0c04380532326005428980710dfe1c0c31680ad01d2025c12182c2815b0424036409b83a21c0475840878136036441a80c280e3021c00a8071291653c4064810f0d0258c41a34071810e1c0c18d80150a261c1435d80ad00e2168c37483470c6e192440f848880e320d49c786f92e9e1a04112807081b317cc320844881374e3c07a80d901a617cc04d974e815b18b405680e9a3825534b1c40ad80a6464c04b83bf095e035c2198b50812f59f44ae4087815a005404b893500aa5a4c07380532d26043409a937d27ea021c1df889081cf59f49be40ad812e24d400a80ad12060bba056c0150dfe1aec1a086370c7e0e9428b4097815a24d400a8705012e5804483851701ce132cb3e89251329039ea508003071a28f204bc0ad081624dc49a8705015a005420580992862034cb0093cb010201fc28b81e900062c340738097025a03a481f84ff16e103a609692e1207e13fc55e40e795762fac9708a5a815b4e3c056851681af0b74600903f092a40da056d387069252fc33396990bea1c1437f87030972000cac38b8d07c2035c3298b0d0d1a2e149e393f1104e209429186b10e1e56ec95c80ad08c62d2c54387d916e5035e57c864f0d1a209c38792b90d8e2b841d68aee812f265497e830a80e30b1c850891d13320aa427f90b8802b01c400a87030dfe1c14375805506760ccc1c1836d0d76025c06b96012956102c04881ad0f06094206bc0d701bb550c28b40d7863601b4b49409781ae017c2ae809701ce111a02fd37d12fa04349e7805f0591025e04b817f02f20654b79897d1ce9035eb0080e70591025e28b954303921becb7c401580e2145c02a809700e21bac35d8481098a0054a5083b4817f25f406b409780e2145c26280032b2d01c61c186ed0e0a1bfc38186bb0a26112ca4a807129de0374b3380c3012e26544d389c52dfa272204bc00900fe056c243895312fe02fc04b82528187122c03680b10186439206ec3832dc253bc225949523260ccc02980c90c5a03e449b8101236e0ef4aca80ed03a6260c2bc87ab01ba1e0c0e58977048d03764d781ad035501c61c180dd0896464c28986ed0e0a1bfc35d9389090e01c403f94e101d25804069944b0e7a027404d8345290a06ec1b585cf052d03a6243916f2bfe112414f88010b560ff41d5866505964c0c074957080e30374289848725ba112c8c986eb0dda1bfc0d89217011603d48b784452bfe112414f83910b560ff4332949f059603fc03880e9aeaa0daa06ed1930dd61bb4bba815b036203d41fc40d784ee04e2067c0910472268a066c92d20e21d3c0c682b51e35032e23081c4818f06446d540b39456031459b408f90ea07ea034c2851daa09f4770405b9336432a02ac05b147a1f6c05186db011e016c51e8069146e1ad451f80550a0214b451982a50bde02cc5208517147228ec32794270a46178451883ed0b7a5cd441d87b91016086402d8a3d0b8619944ca808f00d228dca4c946104e60c741cd92170b2e1844aa28a0880ab015418d883f243102ce02d8a3d054a290402a80a30fb628fc51d8777143501564ca805b147a01a451b84f700a902beac594528147290c02d8a3d00aa0254519805b147a01a451b92cd147e193c9a58705146a13ec96c8a3b14620ecc2e3820725190256047805b147a01f43828623270a464c22580b3004a180a047c05b147a01a451b84b9099e0a9426284d109a6290451a8a3f0cda193c0478a430e0a02bc04a8a310b7a4b644378a3314761544b1a85551471023e02d8a3d054a29042688a3f0c9e131451a8069011e28da04ac05b147a17b40348a371a7e4e7416082bd012a084c5048a0b058a553c2df821b01f628cc9f385eb147214840f8405b80b6018c5208069146e028c520805b00d228dc26284d1146a000c51f947b148502a69ab8994811f160c4ca405b815220cc0478a410b62031c02d86c8818f023c05740a9811e02a4057c069146e028c52040a9a56a1f7c0548a3f00d228dc0578a352ed20474521807d146502be0548a3f011e29042d88069146e02bc51992cf148602f6381941d2e8e055c1c240af815228fc33f84650f9a01f42568a43271628ec1d883b907761ca40ef942712fa527a054c08f015e20cc054883914821a140348a37132a13dc05e8a15018e28d434094292eea28e44768487073615b2063c64f0b6201a451b86b508c608ac3368a33045a509c51c40bd811e29045188069146e265427b887b017a124422b8a3a817b01a451b8a41146213cc057883b100628d445584dd147502be520864f0b6201a451b80a30d8902a652186690bb617e4342808f0e1a01a495a87cd1d9a5dac1b6852d147615642a684df076212bc990840d0a32223406494de811f173404783230dfe1032047c08f00d202a4331862701421df2054ca3f0cc617e4b4b86270692282450a8a1b107e16d4329866f0c4a28e4a13853b282e28cc0c585510bba25e440a408f811e1274521408f932a023c25a97b50ffa02bc51a408f80d24d8c4ca8663146e21d404780bd2d2e28c427a811f148602bc51a978d28c23c3c50488ed2b2202a473140bd80d205bc1b0959525fa02140e980871412) (ReplayFast.packedGroup 6 0x22da031c15f0a3d00f638480150e0e029c01e8063014202ec5c68b67064a2b6402a80ab06fe205c096891b108d02ee05080630e0e00542eb80a70bb602fc2e586611e1e0d24065852d0dbe211c42587870f9e1d2c02a837f01de03ec16880bb060224ac5b48b75025a4ecc23186f305fa07cc25091bb034a03840a740fb8bb62b4c5688533159a089ca1383ef159d03be4d780bb13a1032e00a8707014e02842eb80ef017e3c3c1a4803d0b7219842e580150e0e029c2ed80a110921ee440280cb15122744a4d92dd169a1fc45ad40cb909220143dc88470bb602ec53c89af29364b7456687f1159d02ee3fa877f22625b3c05d40bf8e0e0c6c0508063007a00542eb80a701fa212442380cb18561dfc3fa8b7f0ba22b545b180bf0d1a12e433183f701fe2dbc463892f0736046407d40ff8d6613f42318d170c6103f600a8707014e02842eb80efa69a0dfc02a40cb8142018c01e80150e0e029c35985d7108a03fc07e834906c21b3402a837f01de2b6c54482d101961dba07fc8470fea1f3c4248805185621142d786b301fe19442af91772c3a14c418f9789101e2b4c56881f701e20c3402a852d08c60ddc096860f094103fe56d8b6916ea118c3b740fd814e304c02a937d06fe03bc5b4812d23765a5c07e800481df212461596a301de45da07ec12d13a213040be817f07ee1d1c6da40a1802a1c1c0538709161a176c0318b05161e1acc2eb8ac501422c2407e8b071ad2118c116884681fb0154285856b2a0203be1cd84b9118d028600a8707014e1c2458685db00c62c14587803d0b9619842dc89b714fa0154285976b10921ee440280a1161a4b74a4d8b030fe22c02050c9b70bb62c1c2998b01044e509c1f78b0280c703bc03180a11611018e07780150e0e029c3848b0d161e2b142368b0700c65dac282805480c7157c2d78653109230ac29780630cc6518a077c0a1007a0c9438380150bae029c384805506fe018c33183f72f6a1194a308119073603bc9a68849108e30ac3bf80fb81f62b548bb8ada81f703ec5bf92c1151103ee16880bf061245dc3d382ec81df01541bf89cf171a02ac5be8ad9150e536c1ab82d10389028601e846d00c63c3c02a80ef2922028428b40ef8e125ed44be85b90cc2172c38395d701de02841c640ef92ae4bf201ec707002a1c2401e80ef0e623c3c1a485cb014e186402a88eb1d9a211c422877f0fea1e5407d8ac523722bea07dc0a703c22b1c898891f017503be07780a6807b005438380a70e1200f4077cb31161e2e341b995c3108a1e5456d91b90c3100f600a8707014e1acc2eb87090e6203bc02a88eb0c2e3b344098b492d46212442381fd07ae03c425c8c2b22ee0e6c01e866328da518424384850ea61184116846901f607845938377164503ee47187fa81df2cac2bf8b0881d30e2c1a188a30b4616ac22440e7802a1c3206cc46d04d5030e8c9844b0af102fe328865315a902c6999863d2cca17cca8c82d92b8a57fa057d035223206448ff40ad8192550c28c409789925b8a021c2a90025005602180150dfe1c0c04b93f116662c4402a837105ae1adc056866f09162b740ac865316ee02545b58465126e04ac4be80bf05fa121c15187890736243cac48b80815b13140014097808600543828097161a02b45828055158a19b457d864f0d623c84169883b1066200c0578b0725ba2c0c2498b0a815f1f7c23181db0b1a1c7a056c465126e13144be80bf0946121c584839b158a157c47c85e2812f015402180150e0a1c0c0568371015e030c4e38937025602c438280af012e010c02a87030dfe005405682d706e2193c2fb9464812f16f42d885b7012e2d9a061c64f25ae0b5c1b8866f06525e6c3cb85bd0b6216dc3fa8a8716961d6c5be40af8e061c1400a8043015a0b5c02a83710cde193c35880af293602545b989c90b625e6a04ac2d706e20252057c0430e061c1400a80ad00aa0dc416b864f015e2d2c2d8979b138502be021837105ae193c00a86ff0b7a1604a3240ad80aa02b4594966729364b741ca937d16462c9459383070a1204b41c2889f20b502b659785b100aa193c06180ad070a0c1c59180af00062c9c27f812d01ce121c4be80d920f1039e1cd83ad1656157c2b680d989ee26fa057c66f126e1314a14897d1656121c2af839b158e0c2405740ad815a2c9cb3e8937098a22444be932d090d02b65978b2d0ab2136402a849109fe504c05692631646509c2b840c389b201541b6889f0bea0c1c59686f916461a040018b27073a13fca819421015902c62c2878511b902562318d1d03b6118cb8640438e06005459886ff17262c3c3828b8d012a2d6c0618b4d00aa02c45ba9667072a4df45b48509025a41e402182e681871c0c58786ff17260054598809516b6526c5ba805501630b5c281837101610256381801516621bfc5c98b0f012a0dc4061942701de2dfc40d8a8881871c0c37f8b930e0a025400a8b3125ba2dd458783710be60b5c5c68b4d09e6087454480c309fe1d7c5b440c396ea13cc35d949724ba43945bf86eb02e502c6a5189d0815b156432785b1015a2c9c19689c6815b16c402a87e1164a0cb44d04097969650a45be40878fc21544a0b86c080e30e3402a4015802a021c03887050e061d5449b80698006145a00ac071002a1c143818097279e039c9be808500fe))) (q (q (ReplayFast.packedGroup 6 0xad404840078052012c428805700960a6414d802900ee001c09a808500fe02e406a4007800e12e401480272eb6145a003c04b005201dca8f8057000e0174026897d10a209d4040877b23ba39740469185046e568436b91c121c1023602b8029009a0174003804b2a3e01dc428827501021dec4be8fd323ba39741f992451aba0a6c10195cf011a08c4bad86d72b410206943954321a9012e02580292a3e380404091010096015c4be8f7f02ea218a040c02900ae055cbad40298096020402b80c1053200a2060c04d0182046c86a40c180ae0304069d4f101a3528428b40c18182046cb3e92f301a200b4ae990c900ae25f442f81ed1191034602b84a52916145a060c11b00ae0304068822902920a64bd3834705b65df401983bb0ead020608d909c80530204069802903d50206040807f03ca00b409a41498236012c84e40c180ae052408d80c102ee1afc02b8863087e11040bf82532c7905fe4be841482ef046c02690d4829303d40a44157804e522a060c11b01821afc43f817710c5030608d80490096013406081a701ea228c43f836d03461d24401809d1276153c490409d802a02720a4d48b004e034a08dc1490236015a0a4c05708da4df43219518828f47ec1eb91f880f701ec965810a822b0454a39414382c60022085d379021504fe2858410827306cc09c413b89a20c6a08bc2f7022d049609d9058823702649bf41138cba14640f7844b23260c649f2410b94e62fbc2848bdc81e713dc4d140d7802a02fe26280a2816f03f4000409d807a4cca04ac061138d0236014809d049e074a030c06113aa05cc4df8095139202344e79769108a1c3c79089ae812b023496e80b7139d02363ed861900c302fc4e78043012a02349e184d3099e018204ac9c9017e273c0b98995137e1adc3ed89b713a219ec04a40bf802a12440018995011a05bc44589c8811b005404640b7817e019a04ac64f012902ce00a89d4810f17e40434023816e008a054c665075a0cc429c8484810f039c08881c100010046008805f03e1010e1c2804280e702849e1405b802a506c021c015270a021c02180152e8e084402d80731619021e00a8087007a1bd2043c043002a5d1c10880d7010e283c5358a5314b602a43ff80f3161902a69b380a8810f084400a9747008613640438ab917862cdc48b837524c9021e0218aaf04220054ba3804301ae17ac062810b165a2ce405987e109e61544591808729822e32085c3751e0e50c486540d782ae050c0a3813f024a0fbc2d4940f03b502ce5518b2d01662cdc21e8b38817713dc58a407380e6298a021c055002a5d1c001804280b7005437b4043802a084407797470dea016c021808d02dd02c6468810b02264a4a039cbe3157a2f2c0398bf48147041428c40518d120ccc0fd403d802a146c02183830dde005401e867d0d0253c4058844b2326028ca4a80512b8a22741e1828d0586035a028c051131d02c602a80430706028cae283330d0253c400a803d0002112cb7081e90026046c0bf81ad06ba29dc3038a7c81470154b33868129e2005401e8ff511160ce2021c015273e1a04021937d00aa005410894310ed6028c181938508965b840f4801303c61b5454f40a38086084400a867d0d02082c9be943100aa1dacb7592011dea0664821404384220054340863f0db65b9402180a300b7016ca7886a6807b00549cf868115521a0400a81f301621aec377803d150202ec2e480db0db24ab40a481dd1db2469c8d4843716a107761468bc103ba2c620a4d76f25de096205dc6810cfa02ec0a48b0516ca2da45b3864f09e25ada05dc681155102c63408aa90d761a0400a81f30dde19f401e8a810176164c5a28149160a2d945b48b6703ba0bc437080b109e62d8205dc5c92bca1cf405d41f38d0207cc00a867d0d020c6c278920084230054b3241f3946a2aa41bd8b04808707cca188346807b1a0433e82310416010c2f68b0516ca2aa400a821b00aa0dec5b48b0509e22b4416885d9007a1a842a882a72cf22d8a105c383002a506a021c0e70085081e07e81a5000101ce0ee85e500e508067fa819b1d6905fe0bf845883ef13443fe827a83eb066c36841f3845251da0f8c01100a607ec2238093020e21d43fe803309d20fd434741c1838226fa0efc25501f907561c790c083a304dc106403d8bca19e4143400b807a002a0e5c03d065d071e01e8976838b00f41d141c1807a108a0dec03d0bed06ee01e8580836b00f424541b3807a0e4a0d7c03d0b4906ae01e81ae834b00f43c1418b807a0d320c4c03d19bd060601e8a7a82ff00f4a0140e7807a039a0bcc03d156505ce01e89d282cb00f4550415d807a2c820acc03d16b9055e01e8a70829f00f45604149807a2daa0a3c03d17d9050e01e8bda827f00f455f4139807a2f82095c03d177504a601e8b8e824b00f4605411f807a2b7208cc03d162d031e6e280c71bad044601e8366821f129c0b5410b87b20f6c417410984c60f244f34105898a0054a06868123260414237807f08e2522a082d193183a11ba01ac05301320084083816d25ba00d428b851b0392134400a868281ff08040fa824c81fb00f41b540fb89ee2de2077d4ef0a3d038627b835480870b1c02140cb83120e1a05fc4d907a102ee6328a691ef900f601e83228157538c35695a70739028628d87610366) (ReplayFast.packedGroup 6 0x25404f802280a7025404380bd0047008c4df805502e65e3c195403180aa11b409c8031021213e4a4d8ba6806311b402a850b08be04e427c8108804711b404a401f83fa1c62001c04b002a02fc00f88f300a6000c002401f8096005405f80310002008c4c2801f0221012e0da80a7107e01b407088f300964b7423682c309e24d64422870f0a86526c4c2402d8bf200b2002c073000903be26d8004818717e406140a18142001200cc019000903b6b9c800481cf17e418740e38bf2071206cc5f92d8d035e3ed800481ab54b400240c58c060012060c2bb000902e64508004816f0acc00240b1847e0012056c7ef0009028e3658004813f4d2c0024091a7320012046c5f901cd021638580048103182c002407d8bde001203bc5ed0009018e2e4800480c3171c002405d807a5c44016404b8c9e23a200fc01f007a5c42018c1b509e2018c0188adb0c9e012c4c2805d003e20fca9b809d0aa20b0c3f08ad680bb06d42788031158a20fc09684ff15b6193c025866d08c6029c40b837f108e1f3c25083b100ba0164161405d88aa2612025c1b505fe20fa018c1b506b601b2011c1b5006200b404e934b058613c402592d905ca008a018c06300624d2c03084f08063018c02d836d036a13cc03b861b002a16f4002805d09ae5034018883b0586087c4af407780b60c1c1c24063836a06f41a7893e80c3016c1b681b5107e0e1427f82e1060d017600a84f100c204440d58000809706d42de84f326d21b24053883326961f7c08e84f0805b00f402d809d005a012c1c189a700c6017200fc20b2936007c04e805d8096269c00280770b6201f402a805d0e2220f4a2b8a9c80bb012c4d380050fce1d7455b801500b901f60258aaa80bb02f402e4077809605e200fc01f2936039c9cf804b00c6269a02ec10500ba028a00fc03d003e012c00a820b0b22018e55584f702f1012e00a806300fa09d40028261017a015403b8b51160604b4040804b29e21dd431d8b56810302f403e8b5100aa04b40028159138a0984a5b836d16a613fc3ae87e90e9a06840d3851880ef018c03e8275000a098407780bd007a044c2f8828c80c7015401e8033000a018c001827501de0c6c03b81b51dea03140ac407780ee01ea03fc06d01c63bd203dc5df016d01de13a800500c6000c01e80330a3201dc00980ef00b601ec19980f880f7464c18d8033000a0b3c86e80c3051a17ec161922280ef001400196e10a31018e0028275281a0414051805500bb017415c943106a1017623686bf05f202b4326831b217623cc16181b500da071c24140598a021de202bc3ff0201014e00a8514809b06740fa4043813a010a025c01501b1011600a86f0806700549994031802a5072017c0eb0241008e254811e800b273c011802f00aa001409484f700622cbc97585248047008c5c8809d01ae00cc02a800509fe140c5e14033800a136401780150002016ca4890ec805f00bc4e7403180aa001427f80231722035c5b3402f82520d6c56c4023939e0154586867506fe0014282812909ee52ba002cb7300aa008c0178325099a00145c6804b161a2e441bf8817108e1e1c5b3831315b100be01e802c804700bc025846700f60de40118005161a219c018812d06f22e340f08817108e1e1c46e8ac880472c340948005171a193c0258b3f05ae0254022979b00463012018c005171a012c5868b3903c22fba017d2dd00962c3400a802d02e21dc4478805516ce2d644038b84800b2dccb33804b16e64b74268878d28ce215c35e865f161a01540a982b1005e04a40b3816925fa18b403f942300ae018ca94804d025a014c3488031074e00ccab680fd0bbe00141e28e8f20923fec825813102fa0162029c65f08ce1cac2a0833b1722273c1bf82230f8d00c65b982b1005e015c96e84d110ae4bf4316804d00fe54a4025878d28ce1af432f8b0d00aa054c042846702ce20b41d7803103ae1f240969423120a03b409e930d07361a142ba81e70162014c02e871b21e203fc0fc828e80bb400474b84e120760a248324057a9362dca029c05516e600bc19284cd161a014c40b8b9080a704a44248c2b0a6a2df2026c04b16cd00be017867d005a2dca017cb73005e012c5b38b0d070e0de45b9804b025a01349be92dd0216416a026c38706f22dcc02597130216416c02586432ba2528413d404b88da2dca022c12917722cfc2de979a805b005484086f08047008c29d9417075a121c26887ea8047509ca0b802d00460f9c05440238a7600b40e79417041e0eb43328539090a057c01193e6805b14eca0b820f005a1f5c29d93a5282d00b6a14853b282e083c1db8045121608240e9802d286e2074b624045841204a4022818107c50116a0b83b7285215440948045152e2a645498a9501e618ca022d417076e50a42a88129008a2ba45758af315ca18cc27b89ae808b04a42df853b282e083c0e9802d0252195ca1494170aa201143ff8845286e20740258bef276e2faa025c12900962f7425b8bd8809745849ac8c0c808b195cad7402b8eb207540158029896600a41a48759013e014c3f68099020e0084019816b02da00ec15a80910a2e11fc0e493c329361bac1fd81af008a012c1068b45025a2c02025c137035d00a64be8759005216b46d58187001d00a64be875900521ef46d6402992fa05ec0c39002804f)) (q (ReplayFast.packedGroup 6 0x3f401d8279037e592400e801b005207440198878803b001400892dd000e509428d802701fa547c02a810901da0ffc9e189c3134602e410696490469004600692dd2936019c00392dd000a508c041951f00aa034c35e83ff077a00440d490f705920734218819d032e00c48014011806a001a002c00500d20154069800f0d12520c28b80d30d12561c00880d30c02001496e81b9013e526c4d194f701c50046069803f0d12025401b809f131606e2002c0d300aa003c0698689000a4b7428b8039010a0ffcb3b80430c02008400e803703f6009c08481d9016627144d1975f0d66179c008853f047208cc11e884911fa06340668c3f085e3c4a010c005012600841c38027293608ba021c689000a520a01cc0d306a100de3448725012a0c5423c8107073100ce09f8b44805f0e041bf8164805705bc015401f80ba007a012c18b0176046200fc00502de001a00ed6ef111206440ca8d7280230a5425f400f80660042002c00f00b61bac0024017a3e647ac0ce90328027010c006400f80ee0112003c02b001e001c870851321d9001e007804d003a001c86d80e501d63ac43ac8dd6800f00bc009802b001e0094003801702b60c7400f8dd721b601ac3e590ed011a5bdc8724017805e00ac0078025000e3d5c00b871b09861f5439a801f02aa05847f890b9085607f4091885f2156077c860401f8026003c015844b242e42ac0fe83212171005e007802f002600ac012844b2326005c90b81b1011642ac86d80f51d62375c00385e921ca462c26a90b9003e1c8a00bc4b9000e05540b08ff1217243b4343808d21d6254424390db010242ac0fe859f002e10b4a3390d4805f003c0a581451eae25f47f8401d801e0f5c86d40138056003c01280070d0a004c289808521c2436c1eb801d215603c42fd90eb0d3e42e40a881fd0e35009601c80371eae0c746eb4007808e001c758401d801e00ac00990db0a26438487280850d0a036490b813d02aa056c7f88f570cee17a40c2825b2181004e876800f805601540078013003a0414a788200803b004c0078055003a0804015844b29e22064357401d801e00ac2259495009642ea009c00f0056112c026875901ea037c2598365036204f40b1801d00aa017c0178025002500be02a8ff500be42ec17a838b0532427a00ec02b0896464c02d801d004a224c06280c310b5003e0158513002a00bc06f84b312a200ac07a852b00aa01b4005800e805f005402a804900ca00bc1c380530012250c036966700150126015805500e601fc0594013a1c6004c7fa8dd9217643747ad8497009204cc0fe80a48017015400583df01f501b622697130211014e07e81a500a63a9a02fc859219501369808ca90056015464c819d033e31a406f8c328057015401586bf0d760e1c2b0402b8a2e015401583cf0d11010e0048206807f1344004402b928a1d6402a800d01a201c4063803f03aa00ac02180cf0169010e093829301ee0274074403f801a03f44698008806701b40268e91032a3ff2017c03f0135009e0428008802300cc441400980120c6c0018011044a1afc02a804300be1d64044802701ea06c409e8163014e40d47ca8e1b020642c48e091f9028e47f4216802e814f000c18d8055004e06747f295c523821f44821808d01810226112801100060c6c004805f00aa037c0448197210e02649be810d08da05b2044c2250022000c18d800900be037c06e90b080bf015402f8089014e5bfc77440a7833e065c75c40898192106ca45405f83fe067c0ce8e8c808701544be80270c5a12cc01f4027815e065c32240098636000c021897d00aa0024259802706a5002602a804312fa0c6c00180112d2618b40ad800900fe02cc85d404380aa017c008804313aa01fe282850b138e018e23689c880bf01541b6831b00060044044807f0336018c039805f1205022618d80030d7e1d64013895280ff3bbc73981851d4a06247734063a07a3cdc0c28fe5031240ca008c06300aa1afc001831b002200240ad81551f3a40fc0448ef100fe47cc0c2921881131d64489407f833242e40c491fe80230c6c001806300aa1afc88f80110326063c778903f0eb225f446c401180c6000c18d90b900aa47fc19980270021018e00189af014e0234059868b05021b8c42387870fea274432982fb0aa226dc07789a701122732021c6bf005a01dc1058043002a018c06d8055134e0c6c03f40a78636000c910409f8df6157202bd1930a26015a048cb7909ee13d4095402786661afc3ac8026807b20dc04a403389ca1db200ec03d005a0242006c00d013e00740118143014e18b4b82816f022206ac8c9800902aa00ccb4381150ff100ce0e18055017e00cc96583be806718f42478033070d02fe05f80e103363ce40c18db481c339d40c18d7c817f490c71992351f523bec44c904e817b04941028f25033241e2053c00d02de4b740888023013e06ac0048155001a016c02a91c111fe090204fc111001a1e0401180550356027c2a987590c01027e011809f0222006a04fc02303560444006805512fa041c08740878a6e085a036c04d032e067c743400d8222003402a806d037625f40ea400d80da0034011406d8376044486081bb00460154036805300e70554004406d8376008c64a8ea70eb201b40ad814080db06ecbe18ea680a7066c7f3402380a6) (q (ReplayFast.packedGroup 5 0x841c38011000e25f402a8333000a023a008c0110016035a008c00d00120c6c00180fd034a251a005c007001618b40058011000a21d2008c00b020e0084008805500264df40174013802600c400a801100aa4df41c388ff007a01d2009c031002a0044a41800b020e01549be800502da02640074011898a00440648516802300c442e808c801700c4005808d03ee001a005c031002600142898015011a006c42e827b000e5654981806f0132002ca41802d0a5257fc065400b8062004c046801b10ba001c289827b26060264002959500de11aca93844b001a01549c48015067e02f4008800b01b22464125809106fe009200dc0130192001a009c031002a01540038005005600cc014801b0592520c19b8013036e008a014c005000e1e0402a87590c4200a40c4800e806702340184011800e0014aca805500620054a4180bd0ece045c00884f7025d00c628d81430a2900be028800e805b16ec0e18185030e3692014c09f0371008e9be94e6802743dc0cb819d010d0046017814f06f60572000c1730002004c04a801101ae0022008c013002200141ee8095000200a401683590c1a21149b38023269e271c4e18463015a0fa4273402d8002035a014c001134e035c00880550702268c2df8013000a0f7404a8359299a212461589d10c9e20844e489c70396118c0148059138900a600080610d7e01f4a13970107e202c44e580b70145008e00289c88027018c008800101ae1a2c011800101ae00244d1801100aa1414019860c8023000400f89d4800305cc0188095005a275401a80550a164e4c422870f0002004401483490025004602a803100225df44db82812f0500a6018809500225204a1a80e6800300d402a850b27262114387801306920002009c79b135d000602a803506da00dc00880010d8626dc014850b2726211c3c38849185616c44d7801300f60b44268820929aa272c18180aa806f142c9c988450e1e211c3e787871092201433985db0b620ab436288e50c3a187c4db812d093e535425083cd0b824e8a01ac9c7006300c400884650d5e01e4a82884f0082025a019c8450e1e4b1c4d740318026004605989af002205cc32b89b705025a42008c011016600c40b9401192860042018c9af138e19cc0d2800d005a004432b85db139a001429689c90dbe13440a686711092270c16f8c2b01525cc44e5402980ce4b740e54021800a53aa00ec00312cd001600e80052786599c050862d00ad00760038011000a13443168856800b11b40024011801a00240468206800b0014034801e800b003496e8005000e5094008851b278602e41ff951f01da015435e804f004e) (ReplayFast.packedGroup 2 0x1000a001c00680030016007c1c5802701a9001e003862d000600340078333001646dc0d28207010a0072001c00b01ae015400380c9001a0024001400f8276002c225801929290016002800b003d000e07e831b0006069400b400580aa0014003801112fa041c0078021000d00160038011020e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29912 : (runProg 6 (evenMask 217) (s29912,get4 s29912 0) p29912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h79 h90 h91 h96 h104 h106 h110 h111 h112 h115
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7197,(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R (R Z4895 u78 78) u115 115),(R Z7704 u64 64),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),(R Z5856 u115 115),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2883 u64 64),(R Z6815 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R Z4072 u32 32) u79 79) u96 96),(R (R Z7291 u64 64) u111 111),(R u68 Z169 68)⟩,⟨Z1136,(R (R Z5118 u32 32) u96 96),(R (R Z7819 u104 104) u110 110),Z1136⟩,⟨(R u106 Z2178 106),(R Z6224 u111 111),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3037 121),Z6899,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z387,(R (R Z4370 u32 32) u96 96),(R Z7420 u111 111),Z387⟩,⟨Z1367,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1367,Z1367⟩,⟨Z2415,Z6486,Z2415,Z2415⟩,⟨Z3295,(R Z7000 u64 64),Z3295,Z3295⟩⟩,⟨⟨Z669,Z4690,Z7550,Z669⟩,⟨Z1573,(R (R Z5641 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u53 Z2723 53),(R Z6725 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3568,Z7105,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3841,Z7227,(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4961 u79 79) u91 91) u115 115),(R (R Z7731 u64 64) u111 111),(R u117 Z1053 117)⟩,⟨Z1969,(R Z6006 u104 104),Z1969,Z1969⟩,⟨(R u57 Z2920 57),Z6834,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4166,(R Z7332 u13 13),(R u65 Z219 65)⟩,⟨Z1178,(R Z5220 u91 91),(R (R Z7843 u110 110) u111 111),Z1178⟩,⟨Z2215,(R Z6274 u13 13),Z2215,Z2215⟩,⟨Z3097,(R Z6917 u13 13),Z3097,Z3097⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4451 u32 32) u96 96) u115 115),Z7442,(R Z462 u42 42)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5508 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6546 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7028 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R Z728 u13 13),(R (R Z4748 u78 78) u79 79),(R Z7602 u111 111),(R Z728 u13 13)⟩,⟨(R Z1736 u42 42),Z5659,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2744 117),Z6743,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3613,(R Z7127 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,Z7246,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R (R (R Z4989 u32 32) u79 79) u96 96),(R (R Z7758 u64 64) u104 104),Z1098⟩,⟨Z2022,Z6094,Z2022,Z2022⟩,⟨(R u121 Z2939 121),(R Z6853 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z281,Z4238,(R (R Z7359 u13 13) u111 111),Z281⟩,⟨Z1221,Z5312,Z1221,Z1221⟩,⟨(R Z2267 u48 48),(R Z6334 u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3158,(R Z6940 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),Z4472,(R Z7470 u110 110),(R u4 Z551 4)⟩,⟨Z1496,Z5584,Z1496,Z1496⟩,⟨Z2608,(R Z6630 u104 104),Z2608,Z2608⟩,⟨Z3424,(R Z7049 u110 110),Z3424,Z3424⟩⟩,⟨⟨Z864,(R Z4824 u78 78),Z7650,Z864⟩,⟨(R Z1815 u115 115),(R Z5720 u115 115),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2763 53),(R Z6761 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3689,Z7150,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7269 u111 111),(R u4 Z152 4)⟩,⟨Z1119,(R Z5028 u79 79),(R (R Z7793 u64 64) u110 110),Z1119⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u121 Z2977 121),(R (R Z6878 u110 110) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7389 u13 13) u111 111),(R u4 Z339 4)⟩,⟨Z1299,(R Z5359 u90 90),Z1299,Z1299⟩,⟨(R Z2318 u13 13),Z6414,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3233 u64 64),(R Z6979 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4542,(R Z7500 u64 64),(R u68 Z589 68)⟩,⟨Z1535,(R (R Z5617 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2678,(R Z6688 u64 64),Z2678,Z2678⟩,⟨Z3495,Z7072,Z3495,Z3495⟩⟩,⟨⟨Z940,(R (R Z4854 u78 78) u115 115),(R (R Z7682 u110 110) u111 111),Z940⟩,⟨(R u68 Z1854 68),Z5752,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z6784,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3735,(R Z7174 u13 13),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3803,(R Z7201 u64 64),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4908 u32 32) u79 79) u96 96),Z7713,(R u68 Z1006 68)⟩,⟨Z1928,Z5861,Z1928,Z1928⟩,⟨Z2900,Z6820,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z173 68),(R Z4100 u79 79),(R Z7297 u13 13),(R u68 Z173 68)⟩,⟨Z1155,(R (R Z5124 u32 32) u96 96),Z7825,Z1155⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6236 u13 13),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3073 u64 64),Z6903,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4425 u32 32) u96 96),Z7425,(R u65 Z421 65)⟩,⟨Z1398,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1398,Z1398⟩,⟨Z2419,Z6496,Z2419,Z2419⟩,⟨(R u112 Z3304 112),Z7009,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R Z676 u13 13),(R Z4698 u115 115),Z7567,(R Z676 u13 13)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5645 u32 32) u96 96) u115 115),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2728 53),(R Z6730 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3577,(R Z7112 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7232 u104 104),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z4971 u79 79),(R Z7738 u111 111),(R u117 Z1064 117)⟩,⟨(R Z1975 u110 110),(R Z6026 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2927 57),(R Z6838 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z248,Z4175,(R (R Z7339 u13 13) u110 110),Z248⟩,⟨Z1186,(R (R Z5238 u32 32) u96 96),(R (R Z7851 u64 64) u110 110),Z1186⟩,⟨Z2230,(R (R Z6284 u13 13) u111 111),Z2230,Z2230⟩,⟨Z3101,(R Z6923 u13 13),Z3101,Z3101⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4455 u32 32) u96 96),(R Z7450 u111 111),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1470 u13 13),(R (R Z5513 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6570,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R (R Z7033 u64 64) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R Z779 u32 32),(R Z4773 u78 78),(R (R Z7631 u64 64) u111 111),(R Z779 u32 32)⟩,⟨(R u106 Z1749 106),Z5676,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2749 117),(R Z6747 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3635,(R Z7133 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,Z7250,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R Z4998 u79 79),(R (R Z7763 u110 110) u111 111),Z1103⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6106 u13 13),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2944 121),(R Z6859 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z303,(R (R Z4255 u90 90) u91 91),(R (R Z7367 u13 13) u111 111),Z303⟩,⟨Z1231,(R Z5336 u90 90),Z1231,Z1231⟩,⟨(R u112 Z2274 112),(R Z6348 u64 64),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3182 u64 64),(R Z6945 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4491,(R (R Z7476 u104 104) u111 111),(R u4 Z560 4)⟩,⟨Z1500,(R (R (R Z5593 u32 32) u96 96) u115 115),Z1500,Z1500⟩,⟨Z2623,Z6646,Z2623,Z2623⟩,⟨Z3464,(R Z7053 u13 13),Z3464,Z3464⟩⟩,⟨⟨Z887,(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z7657 u111 111),Z887⟩,⟨(R u4 Z1822 4),Z5724,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2783 117),(R Z6768 u13 13),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3694,(R (R Z7159 u104 104) u110 110),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4006 u78 78),(R Z7275 u111 111),(R u4 Z157 4)⟩,⟨Z1123,(R Z5035 u79 79),(R Z7800 u111 111),Z1123⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6172 u13 13),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),(R Z6883 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4326 u91 91),(R (R (R Z7394 u13 13) u64 64) u110 110),(R u4 Z346 4)⟩,⟨Z1305,(R Z5386 u90 90),Z1305,Z1305⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6426 u104 104),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3242,Z6983,Z3242,Z3242⟩⟩,⟨⟨Z645,Z4606,(R Z7509 u111 111),Z645⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5622 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2691,(R (R Z6700 u64 64) u110 110),Z2691,Z2691⟩,⟨Z3505,(R Z7078 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z4868 u78 78),(R (R Z7686 u64 64) u111 111),(R (R Z968 u91 91) u115 115)⟩,⟨Z1871,Z5795,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z6790 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3741,(R Z7179 u13 13),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R Z7211 u110 110),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z4934 u79 79),(R (R Z7720 u104 104) u111 111),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5867 u115 115),Z1937,Z1937⟩,⟨(R Z2908 u104 104),(R Z6825 u110 110),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4126 u90 90),(R (R Z7304 u13 13) u111 111),(R u65 Z202 65)⟩,⟨Z1161,Z5139,(R (R Z7834 u104 104) u111 111),Z1161⟩,⟨Z2189,(R Z6250 u13 13),Z2189,Z2189⟩,⟨Z3083,Z6908,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4437 u32 32) u96 96),(R Z7430 u110 110),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2426 u48 48),(R Z6510 u104 104),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3337,(R Z7018 u110 110),Z3337,Z3337⟩⟩,⟨⟨Z712,Z4722,Z7579,Z712⟩,⟨(R u65 Z1689 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),Z6734,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3586,(R Z7117 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z7237 u64 64),(R u65 Z33 65)⟩,⟨Z1076,(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z7748 u104 104),Z1076⟩,⟨Z1982,(R Z6038 u13 13),Z1982,Z1982⟩,⟨(R u121 Z2931 121),Z6843,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z254,Z4183,(R Z7344 u13 13),Z254⟩,⟨Z1205,(R (R Z5244 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2238 u111 111),Z6302,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6929 u13 13) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z515,(R (R Z4461 u32 32) u96 96),(R Z7457 u110 110),Z515⟩,⟨Z1474,(R (R Z5518 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2582,Z6602,Z2582,Z2582⟩,⟨Z3388,(R Z7037 u13 13),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4793 u78 78) u90 90),(R Z7639 u110 110),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨(R u53 Z2755 53),Z6752,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3645,(R Z7139 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3974 u78 78) u79 79),(R Z7254 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z5003 u79 79),(R (R Z7767 u64 64) u111 111),Z1108⟩,⟨Z2033,Z6122,Z2033,Z2033⟩,⟨(R u57 Z2948 57),(R Z6865 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z323,(R Z4266 u90 90),(R Z7375 u13 13),Z323⟩,⟨(R u57 Z1239 57),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6370,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3205 u110 110),Z6964,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z566 4),Z4499,(R Z7484 u110 110),(R u4 Z566 4)⟩,⟨Z1508,(R (R Z5599 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2666,(R (R Z6662 u104 104) u111 111),Z2666,Z2666⟩,⟨Z3470,(R (R Z7062 u13 13) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z903,(R (R (R Z4835 u32 32) u78 78) u96 96),Z7665,Z903⟩,⟨(R u4 Z1831 4),Z5731,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),(R (R Z6773 u13 13) u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3721,(R Z7163 u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4026 u78 78),(R (R Z7280 u104 104) u111 111),(R u68 Z161 68)⟩,⟨Z1127,(R Z5052 u79 79),(R Z7806 u104 104),Z1127⟩,⟨(R u121 Z2125 121),Z6194,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z6889,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4338 u91 91),Z7398,(R u4 Z353 4)⟩,⟨Z1346,(R Z5405 u90 90),Z1346,Z1346⟩,⟨(R Z2347 u111 111),(R Z6448 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3258 u111 111),(R Z6989 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4634,(R Z7516 u104 104),(R (R Z649 u78 78) u79 79)⟩,⟨Z1565,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1565,Z1565⟩,⟨(R Z2713 u115 115),Z6713,(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3540,Z7083,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z976 4),(R Z4873 u78 78),(R Z7693 u110 110),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z5815,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2836 117),Z6795,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3775,(R (R Z7185 u13 13) u111 111),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7221 u104 104),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4951 u79 79) u90 90),(R (R Z7727 u110 110) u111 111),Z1023⟩,⟨Z1947,(R Z5966 u13 13),Z1947,Z1947⟩,⟨(R u57 Z2914 57),Z6829,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4142,(R (R Z7317 u13 13) u111 111),(R u65 Z212 65)⟩,⟨Z1172,(R Z5183 u115 115),(R (R (R Z7839 u64 64) u104 104) u110 110),Z1172⟩,⟨Z2198,(R Z6260 u13 13),Z2198,Z2198⟩,⟨Z3089,(R Z6913 u110 110),Z3089,Z3089⟩⟩,⟨⟨Z440,(R (R Z4446 u32 32) u96 96),Z7435,Z440⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5455 u91 91),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6526,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3353,(R (R Z7023 u104 104) u110 110),Z3353,Z3353⟩⟩,⟨⟨Z722,(R (R Z4740 u78 78) u79 79),(R Z7587 u64 64),Z722⟩,⟨(R u65 Z1703 65),Z5654,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2740 117),Z6739,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3594,Z7123,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R Z7242 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R (R (R Z4985 u32 32) u79 79) u96 96),(R Z7753 u64 64),Z1090⟩,⟨Z1998,(R Z6077 u104 104),Z1998,Z1998⟩,⟨(R u121 Z2935 121),(R Z6847 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4206,(R (R Z7350 u13 13) u111 111),(R Z275 u78 78)⟩,⟨Z1209,Z5264,Z1209,Z1209⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6935,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4466 u32 32) u96 96),Z7461,(R (R Z544 u79 79) u91 91)⟩,⟨Z1484,Z5555,Z1484,Z1484⟩,⟨Z2599,(R Z6618 u111 111),Z2599,Z2599⟩,⟨Z3417,Z7043,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4807 u78 78) u91 91),(R Z7646 u104 104),(R u65 Z845 65)⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨(R u53 Z2759 53),Z6757,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3675,Z7143,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3986 u78 78) u90 90),(R Z7261 u110 110),(R u4 Z144 4)⟩,⟨Z1115,(R Z5021 u79 79),(R Z7785 u104 104),Z1115⟩,⟨(R Z2052 u48 48),Z6138,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2955 57),(R (R Z6873 u64 64) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4302 u90 90),(R (R (R Z7384 u13 13) u104 104) u110 110),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6390 u111 111),Z2295,Z2295⟩,⟨(R Z3209 u110 110),(R Z6970 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z581 68),Z4518,(R Z7488 u64 64),(R u68 Z581 68)⟩,⟨Z1518,(R (R Z5604 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2671,(R Z6674 u110 110),Z2671,Z2671⟩,⟨Z3488,(R Z7066 u13 13),Z3488,Z3488⟩⟩,⟨⟨(R Z915 u90 90),(R Z4846 u78 78),(R Z7676 u104 104),(R Z915 u90 90)⟩,⟨(R u4 Z1837 4),(R Z5743 u115 115),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),(R (R Z6778 u13 13) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3729,(R (R Z7169 u64 64) u110 110),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4042 u78 78),(R (R Z7287 u110 110) u111 111),(R u68 Z165 68)⟩,⟨Z1131,(R (R (R Z5075 u32 32) u90 90) u96 96),(R (R Z7814 u64 64) u110 110),Z1131⟩,⟨(R u106 Z2166 106),Z6214,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3014 57),Z6893,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4352 u91 91) u115 115),Z7409,(R u68 Z371 68)⟩,⟨Z1358,(R Z5413 u90 90),Z1358,Z1358⟩,⟨Z2368,Z6462,Z2368,Z2368⟩,⟨(R Z3263 u111 111),(R Z6995 u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z665,Z4679,(R Z7530 u64 64),Z665⟩,⟨Z1569,(R (R Z5631 u32 32) u96 96),Z1569,Z1569⟩,⟨(R Z2717 u115 115),Z6719,(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3550,Z7093,Z3550,Z3550⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4889 u78 78) u115 115),(R Z7699 u104 104),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z5836,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,Z6801,Z2859,Z2859⟩,⟨Z3782,Z7191,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R Z7198 u110 110),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R Z4898 u78 78),(R Z7706 u104 104),(R u68 Z999 68)⟩,⟨Z1919,Z5858,Z1919,Z1919⟩,⟨Z2892,Z6816,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z170 68),(R Z4080 u79 79),(R Z7292 u64 64),(R u68 Z170 68)⟩,⟨Z1137,(R (R Z5119 u32 32) u96 96),(R Z7821 u104 104),Z1137⟩,⟨(R u106 Z2182 106),Z6226,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3050 u91 91) u115 115),(R Z6900 u64 64),(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4421 u32 32) u96 96),Z7421,(R u1 Z389 1)⟩,⟨Z1394,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1394,Z1394⟩,⟨Z2416,(R Z6490 u64 64),Z2416,Z2416⟩,⟨(R u112 Z3296 112),(R Z7005 u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z670,Z4692,(R Z7555 u104 104),Z670⟩,⟨Z1594,(R (R Z5642 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u53 Z2724 53),Z6726,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3570,Z7107,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,Z7228,(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R (R Z4964 u79 79) u91 91),(R Z7732 u64 64),(R u117 Z1056 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6010,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2921 57),(R Z6835 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z225,(R Z4170 u115 115),(R Z7333 u13 13),Z225⟩,⟨Z1179,(R (R Z5222 u32 32) u96 96),(R Z7844 u110 110),Z1179⟩,⟨Z2223,(R (R Z6278 u13 13) u110 110),Z2223,Z2223⟩,⟨Z3098,(R Z6920 u13 13),Z3098,Z3098⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4452 u32 32) u96 96) u115 115),Z7444,(R Z464 u42 42)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5509 u32 32) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6554 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7030 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z730,(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z7604 u64 64),Z730⟩,⟨(R Z1738 u42 42),Z5660,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2745 117),(R Z6744 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3620,Z7128,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R Z7247 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R (R (R Z4990 u32 32) u79 79) u96 96),(R Z7759 u110 110),Z1100⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6098 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2940 121),(R Z6855 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z290,Z4242,(R Z7360 u13 13),Z290⟩,⟨Z1224,(R (R Z5313 u90 90) u91 91),Z1224,Z1224⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6338 u111 111),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3177,(R Z6942 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u4 Z554 4),Z4478,(R Z7471 u111 111),(R u4 Z554 4)⟩,⟨Z1497,(R (R Z5587 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2609,Z6634,Z2609,Z2609⟩,⟨Z3425,(R Z7050 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z879,(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z7651 u64 64),Z879⟩,⟨(R Z1816 u115 115),Z5721,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2780 117),Z6762,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3690,(R Z7154 u110 110),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7272 u104 104),(R u4 Z153 4)⟩,⟨Z1120,(R Z5032 u79 79),(R Z7794 u111 111),Z1120⟩,⟨(R u57 Z2095 57),(R Z6166 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6879 u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z7391 u13 13) u64 64),(R u4 Z340 4)⟩,⟨Z1300,(R (R Z5368 u90 90) u115 115),Z1300,Z1300⟩,⟨(R Z2319 u13 13),Z6418,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3234 u64 64),Z6980,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4552,Z7501,(R u68 Z590 68)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5619 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2679,(R (R Z6690 u110 110) u111 111),Z2679,Z2679⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩,⟨⟨(R Z964 u91 91),(R Z4855 u78 78),(R Z7683 u110 110),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z5792,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),Z6786,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3737,(R Z7176 u13 13),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,Z7204,(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z7715 u111 111),(R u68 Z1008 68)⟩,⟨Z1931,(R Z5864 u115 115),Z1931,Z1931⟩,⟨Z2903,Z6821,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4104 u79 79) u115 115),(R Z7298 u13 13),(R u68 Z174 68)⟩,⟨Z1157,(R (R Z5125 u32 32) u96 96),(R (R Z7827 u110 110) u111 111),Z1157⟩,⟨(R u106 Z2186 106),(R Z6238 u13 13),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3074 u64 64),Z6905,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4426 u32 32) u96 96),Z7426,(R u65 Z422 65)⟩,⟨Z1403,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z1403,Z1403⟩,⟨Z2420,Z6498,Z2420,Z2420⟩,⟨(R u112 Z3307 112),(R Z7010 u104 104),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z678,(R Z4702 u115 115),Z7568,Z678⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z5646 u32 32) u96 96) u115 115),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2729 53),Z6731,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3581,Z7113,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7234 u110 110),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z4975 u79 79),(R Z7740 u64 64),(R u117 Z1065 117)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6028 u64 64),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2928 57),Z6839,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z249,Z4178,(R (R Z7340 u13 13) u111 111),Z249⟩,⟨Z1189,(R (R Z5239 u32 32) u96 96),(R (R Z7852 u64 64) u111 111),Z1189⟩,⟨Z2235,(R Z6286 u13 13),Z2235,Z2235⟩,⟨Z3102,(R (R Z6926 u13 13) u104 104),Z3102,Z3102⟩⟩,⟨⟨Z493,(R (R Z4457 u32 32) u96 96),Z7451,Z493⟩,⟨(R Z1471 u13 13),(R (R Z5515 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2560,(R Z6578 u104 104),Z2560,Z2560⟩,⟨Z3384,(R Z7034 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4784 u78 78) u90 90) u91 91),Z7633,(R Z780 u48 48)⟩,⟨(R u106 Z1752 106),Z5681,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2751 117),(R Z6748 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3637,(R Z7134 u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R Z7251 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,(R Z4999 u79 79),(R Z7764 u110 110),Z1104⟩,⟨(R (R Z2028 u104 104) u111 111),Z6110,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2945 121),(R Z6860 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z304,(R (R (R Z4261 u32 32) u90 90) u96 96),(R (R Z7369 u13 13) u64 64),Z304⟩,⟨(R Z1232 u96 96),(R Z5339 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2275 112),Z6358,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3183,Z6957,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z561 4),Z4492,(R Z7477 u104 104),(R u4 Z561 4)⟩,⟨Z1505,(R (R Z5594 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2634,(R Z6650 u64 64),Z2634,Z2634⟩,⟨Z3465,(R Z7056 u13 13),Z3465,Z3465⟩⟩,⟨⟨Z888,(R (R (R Z4832 u32 32) u78 78) u96 96),Z7658,Z888⟩,⟨(R u4 Z1825 4),Z5728,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R Z6769 u13 13),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3696,(R (R Z7160 u104 104) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),Z7276,(R u4 Z158 4)⟩,⟨Z1124,(R (R Z5047 u79 79) u115 115),Z7801,Z1124⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6174,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),Z6884,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4328 u91 91),(R (R Z7395 u13 13) u111 111),(R u4 Z347 4)⟩,⟨Z1310,(R Z5393 u90 90),Z1310,Z1310⟩,⟨(R (R Z2344 u110 110) u111 111),Z6430,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3244,Z6985,Z3244,Z3244⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4610,Z7510,(R (R Z646 u78 78) u79 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5623 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2703,(R Z6702 u111 111),Z2703,Z2703⟩,⟨Z3527,(R Z7079 u111 111),Z3527,Z3527⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z4870 u78 78),Z7688,(R (R Z969 u91 91) u115 115)⟩,⟨(R u53 Z1874 53),(R Z5807 u115 115),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z6791,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3750,(R (R Z7182 u13 13) u104 104),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R Z7212 u111 111),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R (R Z4938 u79 79) u90 90),(R Z7721 u104 104),(R u68 Z1015 68)⟩,⟨Z1939,Z5869,Z1939,Z1939⟩,⟨(R Z2909 u104 104),(R Z6826 u111 111),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4130 u91 91),(R Z7305 u13 13),(R u65 Z206 65)⟩,⟨Z1163,Z5144,(R Z7835 u104 104),Z1163⟩,⟨Z2193,(R Z6254 u13 13),Z2193,Z2193⟩,⟨Z3084,Z6910,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4438 u32 32) u96 96),(R Z7431 u111 111),(R u65 Z430 65)⟩,⟨Z1418,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1418,Z1418⟩,⟨(R u112 Z2499 112),(R Z6517 u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3341,(R Z7019 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z713,Z4726,Z7580,Z713⟩,⟨(R u65 Z1692 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2736 53),Z6736,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3589,Z7118,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7238,(R u65 Z34 65)⟩,⟨Z1084,(R (R (R Z4980 u32 32) u79 79) u96 96),Z7749,Z1084⟩,⟨Z1984,(R Z6040 u13 13),Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R Z6844 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z257,Z4187,(R (R Z7347 u13 13) u104 104),Z257⟩,⟨(R Z1206 u32 32),(R (R Z5245 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2239,Z6306,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6930 u13 13),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,(R (R Z4462 u32 32) u96 96),(R Z7458 u111 111),Z517⟩,⟨Z1476,(R (R Z5519 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2583,(R Z6606 u104 104),Z2583,Z2583⟩,⟨Z3412,Z7038,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4794 u78 78) u90 90) u115 115),Z7641,(R u1 Z814 1)⟩,⟨Z1782,Z5695,Z1782,Z1782⟩,⟨(R u53 Z2756 53),Z6753,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3647,Z7140,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3978 u78 78),Z7255,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R Z5008 u79 79),(R Z7768 u64 64),Z1110⟩,⟨Z2034,Z6126,Z2034,Z2034⟩,⟨(R u57 Z2950 57),(R (R Z6870 u104 104) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4272 u90 90),(R (R Z7379 u13 13) u110 110),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6374,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3206,(R Z6965 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z574 68),Z4502,(R (R Z7485 u64 64) u110 110),(R u68 Z574 68)⟩,⟨Z1509,(R (R Z5600 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2667,(R Z6666 u104 104),Z2667,Z2667⟩,⟨Z3471,(R Z7063 u13 13),Z3471,Z3471⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z7666 u64 64),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),(R Z5738 u115 115),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R Z6774 u13 13),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3725,(R Z7164 u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4034 u78 78),(R Z7281 u104 104),(R u68 Z162 68)⟩,⟨Z1128,(R Z5053 u79 79),(R (R Z7807 u64 64) u104 104),Z1128⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),Z6890,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4340 u91 91),Z7399,(R u68 Z361 68)⟩,⟨Z1347,(R (R Z5408 u90 90) u115 115),Z1347,Z1347⟩,⟨Z2356,Z6450,Z2356,Z2356⟩,⟨Z3259,Z6990,Z3259,Z3259⟩⟩,⟨⟨(R Z651 u79 79),Z4638,Z7520,(R Z651 u79 79)⟩,⟨Z1566,(R (R Z5628 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2714 u115 115),Z6714,(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3545,Z7084,Z3545,Z3545⟩⟩,⟨⟨(R u4 Z978 4),(R Z4875 u78 78),(R Z7694 u111 111),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5816,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),Z6796,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3776,(R Z7186 u13 13),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R Z7223 u110 110),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R Z7728 u110 110),(R u53 Z1027 53)⟩,⟨Z1948,Z5970,Z1948,Z1948⟩,⟨(R u57 Z2916 57),Z6830,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4143,(R (R Z7328 u13 13) u110 110),(R u65 Z213 65)⟩,⟨Z1174,Z5188,(R (R Z7840 u104 104) u111 111),Z1174⟩,⟨Z2207,(R Z6262 u13 13),Z2207,Z2207⟩,⟨Z3091,(R Z6914 u111 111),Z3091,Z3091⟩⟩,⟨⟨Z446,(R (R Z4447 u32 32) u96 96),(R Z7438 u104 104),Z446⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5486 u91 91),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z6530 u64 64),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3355,(R (R Z7024 u104 104) u111 111),Z3355,Z3355⟩⟩,⟨⟨Z723,(R (R Z4742 u78 78) u79 79),(R Z7591 u104 104),Z723⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨(R u117 Z2741 117),Z6740,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3595,(R Z7124 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,Z7243,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R (R (R (R Z4986 u32 32) u79 79) u96 96) u115 115),(R (R Z7755 u104 104) u110 110),Z1093⟩,⟨Z2001,(R Z6078 u104 104),Z2001,Z2001⟩,⟨(R u121 Z2936 121),(R Z6850 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4218,(R (R Z7352 u13 13) u64 64),(R Z276 u78 78)⟩,⟨Z1212,Z5281,Z1212,Z1212⟩,⟨Z2252,Z6322,Z2252,Z2252⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6936,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4467 u32 32) u96 96),(R Z7462 u104 104),(R (R Z545 u79 79) u91 91)⟩,⟨Z1485,Z5563,Z1485,Z1485⟩,⟨Z2601,Z6622,Z2601,Z2601⟩,⟨Z3418,Z7044,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4809 u78 78) u91 91),Z7647,(R u65 Z849 65)⟩,⟨Z1802,Z5707,Z1802,Z1802⟩,⟨(R u53 Z2760 53),(R Z6758 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3677,(R Z7144 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3987 u78 78) u90 90),(R Z7262 u111 111),(R u4 Z145 4)⟩,⟨Z1116,(R Z5025 u79 79),(R Z7787 u110 110),Z1116⟩,⟨Z2053,Z6142,Z2053,Z2053⟩,⟨(R u121 Z2973 121),(R Z6874 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4303 u90 90),(R (R (R Z7385 u13 13) u104 104) u111 111),(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2296,(R Z6398 u64 64),Z2296,Z2296⟩,⟨Z3211,Z6972,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z583 68),Z4520,Z7490,(R u68 Z583 68)⟩,⟨Z1519,(R (R Z5605 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2672,(R Z6678 u111 111),Z2672,Z2672⟩,⟨Z3489,(R (R Z7067 u13 13) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z916 u90 90),(R Z4847 u78 78),(R (R Z7677 u64 64) u104 104),(R Z916 u90 90)⟩,⟨(R u4 Z1838 4),Z5748,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3730,(R Z7170 u111 111),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z7288 u110 110),(R u68 Z166 68)⟩,⟨Z1132,(R Z5084 u90 90),(R (R Z7816 u64 64) u111 111),Z1132⟩,⟨(R u106 Z2171 106),(R Z6218 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3015 57),(R Z6895 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4358 u91 91),Z7411,(R u68 Z372 68)⟩,⟨Z1363,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨Z2412,Z6466,Z2412,Z2412⟩,⟨Z3291,(R Z6997 u110 110),Z3291,Z3291⟩⟩,⟨⟨Z666,Z4682,(R Z7538 u64 64),Z666⟩,⟨Z1570,(R (R (R Z5638 u32 32) u96 96) u115 115),Z1570,Z1570⟩,⟨Z2718,Z6720,Z2718,Z2718⟩,⟨Z3563,Z7095,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z986 4),(R Z4890 u78 78),Z7700,(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),Z5837,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2878,(R Z6803 u111 111),Z2878,Z2878⟩,⟨Z3783,Z7192,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R Z7199 u111 111),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R Z4899 u78 78),Z7710,(R u68 Z1002 68)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨Z2894,Z6818,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z171 68),(R Z4085 u79 79),(R Z7295 u13 13),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z5121 u32 32) u96 96),(R (R Z7822 u64 64) u104 104),Z1146⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6232 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3052,(R Z6901 u13 13),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4422 u32 32) u96 96),Z7423,(R u65 Z415 65)⟩,⟨Z1396,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1396,Z1396⟩,⟨Z2417,(R Z6492 u64 64),Z2417,Z2417⟩,⟨(R u112 Z3298 112),(R Z7006 u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z671,(R Z4694 u115 115),(R Z7558 u111 111),Z671⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z5643 u32 32) u96 96) u115 115),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2725 53),(R Z6728 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3574,Z7108,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7229,(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4966 u32 32) u79 79) u96 96),(R Z7735 u104 104),(R u117 Z1058 117)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6014 u110 110),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2922 57),(R Z6836 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z228,(R Z4171 u115 115),(R Z7335 u13 13),Z228⟩,⟨Z1180,(R (R Z5235 u32 32) u96 96),(R (R Z7847 u64 64) u111 111),Z1180⟩,⟨Z2224,(R (R Z6280 u13 13) u110 110),Z2224,Z2224⟩,⟨Z3099,(R Z6921 u13 13),Z3099,Z3099⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4453 u32 32) u96 96),(R Z7447 u104 104),(R Z466 u42 42)⟩,⟨Z1447,(R (R Z5510 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6562,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,(R (R Z7031 u110 110) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R Z731 u13 13),(R Z4764 u78 78),(R Z7612 u104 104),(R Z731 u13 13)⟩,⟨(R u106 Z1743 106),Z5661,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2747 117),(R Z6745 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3632,(R Z7131 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,Z7248,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R Z4993 u79 79),(R Z7760 u111 111),Z1101⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6100 u64 64),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2942 121),(R Z6857 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z301,Z4250,(R (R Z7361 u13 13) u64 64),Z301⟩,⟨(R Z1229 u96 96),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6342,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3179 u64 64),(R Z6943 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4482,Z7472,(R u4 Z555 4)⟩,⟨Z1498,(R (R Z5589 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2610,(R Z6638 u110 110),Z2610,Z2610⟩,⟨Z3427,Z7051,Z3427,Z3427⟩⟩,⟨⟨Z882,(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z7654 u104 104),Z882⟩,⟨(R Z1817 u115 115),Z5722,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2781 117),(R Z6764 u13 13),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3691,(R Z7155 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7273,(R u4 Z154 4)⟩,⟨Z1121,(R Z5033 u79 79),(R (R Z7795 u64 64) u111 111),Z1121⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6168 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6880 u64 64) u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R (R Z7392 u13 13) u110 110) u111 111),(R u4 Z341 4)⟩,⟨Z1301,(R Z5369 u90 90),Z1301,Z1301⟩,⟨(R Z2320 u13 13),Z6422,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R Z3235 u64 64),(R Z6981 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4590,Z7502,(R u68 Z592 68)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5620 u32 32) u96 96) u115 115),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2683,(R Z6694 u110 110),Z2683,Z2683⟩,⟨Z3501,Z7075,Z3501,Z3501⟩⟩,⟨⟨(R Z966 u115 115),(R Z4856 u78 78),(R (R Z7684 u64 64) u110 110),(R Z966 u115 115)⟩,⟨(R u68 Z1860 68),Z5793,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R Z6787 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3738,(R Z7177 u13 13),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3809,Z7205,(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R Z4925 u79 79),Z7716,(R u68 Z1010 68)⟩,⟨Z1933,(R Z5865 u115 115),Z1933,Z1933⟩,⟨(R Z2906 u104 104),(R Z6823 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z175,(R Z4112 u79 79),(R (R Z7301 u13 13) u104 104),Z175⟩,⟨Z1158,(R (R Z5126 u32 32) u96 96),(R (R Z7831 u64 64) u111 111),Z1158⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6242 u13 13),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3075 u64 64),Z6906,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4433 u32 32) u96 96),Z7427,(R u65 Z424 65)⟩,⟨Z1404,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1404,Z1404⟩,⟨Z2421,Z6502,Z2421,Z2421⟩,⟨(R Z3312 u96 96),(R Z7013 u111 111),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z710,(R Z4708 u115 115),(R Z7575 u111 111),Z710⟩,⟨Z1659,(R (R Z5647 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u53 Z2731 53),(R Z6732 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3583,(R Z7115 u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7235 u111 111),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4976 u79 79),(R Z7744 u110 110),(R u117 Z1067 117)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u57 Z2929 57),Z6841,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z250,Z4179,(R (R Z7342 u13 13) u64 64),Z250⟩,⟨Z1192,(R (R (R Z5242 u32 32) u96 96) u115 115),Z1192,Z1192⟩,⟨(R Z2236 u111 111),Z6294,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3103,(R Z6927 u13 13),Z3103,Z3103⟩⟩,⟨⟨Z512,(R (R Z4458 u32 32) u96 96),(R Z7452 u64 64),Z512⟩,⟨(R Z1472 u13 13),(R (R (R Z5516 u32 32) u96 96) u115 115),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2576,(R Z6592 u111 111),Z2576,Z2576⟩,⟨Z3385,(R (R Z7035 u64 64) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4785 u78 78) u90 90),Z7635,(R (R Z783 u32 32) u48 48)⟩,⟨(R u106 Z1755 106),Z5683,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2752 117),Z6749,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3641,Z7135,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,Z7252,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R Z5000 u79 79),(R (R Z7765 u64 64) u110 110),Z1105⟩,⟨(R Z2029 u111 111),Z6114,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2946,Z6861,Z2946,Z2946⟩⟩,⟨⟨Z306,(R (R (R Z4262 u32 32) u90 90) u96 96),(R (R Z7371 u13 13) u104 104),Z306⟩,⟨(R Z1233 u96 96),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2278,Z6362,Z2278,Z2278⟩,⟨Z3197,(R Z6958 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z563 4),(R Z4496 u115 115),(R Z7480 u111 111),(R u4 Z563 4)⟩,⟨Z1506,(R (R Z5595 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2635,(R Z6652 u64 64),Z2635,Z2635⟩,⟨Z3467,(R Z7057 u13 13),Z3467,Z3467⟩⟩,⟨⟨Z891,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R Z7661 u104 104),Z891⟩,⟨(R u4 Z1827 4),Z5729,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),(R Z6771 u13 13),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3716,(R Z7161 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4014 u78 78),(R Z7278 u104 104),(R u68 Z159 68)⟩,⟨Z1125,(R (R Z5048 u79 79) u115 115),(R Z7803 u104 104),Z1125⟩,⟨(R u121 Z2121 121),Z6178,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3002 57),(R Z6885 u13 13),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4334 u91 91),(R (R (R Z7396 u13 13) u64 64) u111 111),(R u4 Z351 4)⟩,⟨Z1311,(R (R Z5403 u90 90) u115 115),Z1311,Z1311⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6434 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3246,(R Z6986 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4620,(R Z7511 u64 64),(R (R Z647 u78 78) u79 79)⟩,⟨Z1553,(R (R Z5624 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2709,(R (R Z6708 u64 64) u111 111),Z2709,Z2709⟩,⟨Z3531,Z7080,Z3531,Z3531⟩⟩,⟨⟨Z970,(R (R Z4871 u78 78) u115 115),Z7690,Z970⟩,⟨(R u53 Z1879 53),Z5812,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2834 117),(R Z6792 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3756,(R Z7183 u13 13),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,Z7216,(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96),(R Z7723 u110 110),(R u68 Z1016 68)⟩,⟨Z1942,Z5923,Z1942,Z1942⟩,⟨(R Z2910 u104 104),Z6827,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4137 u32 32) u96 96),(R (R Z7306 u13 13) u64 64),(R u65 Z207 65)⟩,⟨Z1164,Z5161,(R (R (R Z7837 u104 104) u110 110) u111 111),Z1164⟩,⟨Z2194,(R Z6256 u13 13),Z2194,Z2194⟩,⟨Z3085,(R Z6911 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4439 u32 32) u96 96),Z7432,(R u65 Z431 65)⟩,⟨(R Z1419 u32 32),(R Z5446 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z6518 u110 110),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3351,(R Z7021 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z714,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z7582 u104 104),Z714⟩,⟨(R u65 Z1698 65),(R (R Z5651 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z6737,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3591,Z7119,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7239,Z35⟩,⟨Z1087,(R (R (R Z4982 u32 32) u79 79) u96 96),(R Z7750 u110 110),Z1087⟩,⟨Z1986,Z6042,Z1986,Z1986⟩,⟨(R u121 Z2933 121),(R Z6845 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z264,(R Z4190 u90 90),(R Z7348 u13 13),Z264⟩,⟨(R Z1207 u32 32),(R (R Z5246 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2240 u111 111),Z6310,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6931 u13 13) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4463 u32 32) u96 96),Z7459,(R (R Z540 u79 79) u91 91)⟩,⟨Z1479,(R (R Z5520 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2585,Z6610,Z2585,Z2585⟩,⟨Z3413,Z7039,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4795 u78 78) u90 90),Z7644,(R u65 Z840 65)⟩,⟨Z1787,(R Z5698 u115 115),Z1787,Z1787⟩,⟨(R u53 Z2757 53),Z6754,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3651,(R Z7141 u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3982 u78 78),(R Z7256 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R Z5009 u79 79),(R (R Z7783 u104 104) u110 110),Z1113⟩,⟨Z2042,Z6130,Z2042,Z2042⟩,⟨(R u57 Z2951 57),(R (R Z6871 u104 104) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4278 u90 90),(R (R Z7380 u13 13) u111 111),(R Z329 u79 79)⟩,⟨(R u57 Z1245 57),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2284 106),(R Z6378 u104 104),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3207 u110 110),(R Z6968 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z577 68),Z4504,(R Z7486 u111 111),(R u68 Z577 68)⟩,⟨Z1510,(R (R Z5602 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2668,(R (R Z6670 u64 64) u104 104),Z2668,Z2668⟩,⟨Z3472,(R (R Z7064 u13 13) u110 110),Z3472,Z3472⟩⟩,⟨⟨Z913,(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z7672 u64 64),Z913⟩,⟨(R u4 Z1834 4),Z5739,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),(R (R Z6775 u13 13) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3726,(R (R Z7167 u110 110) u111 111),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4035 u78 78),(R (R Z7282 u64 64) u104 104),(R u68 Z163 68)⟩,⟨Z1129,(R Z5056 u79 79),Z7810,Z1129⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),Z6891,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4346 u91 91),(R Z7405 u104 104),(R u68 Z365 68)⟩,⟨Z1349,(R (R Z5409 u90 90) u115 115),Z1349,Z1349⟩,⟨Z2357,Z6454,Z2357,Z2357⟩,⟨(R Z3260 u111 111),(R Z6991 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z663,(R Z4674 u115 115),(R Z7521 u64 64),Z663⟩,⟨Z1567,(R (R Z5629 u32 32) u96 96),Z1567,Z1567⟩,⟨(R Z2715 u115 115),(R Z6715 u13 13),(R Z2715 u115 115),(R Z2715 u115 115)⟩,⟨Z3546,Z7087,Z3546,Z3546⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4878 u78 78) u115 115),Z7695,(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),(R Z5828 u115 115),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),Z6799,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3778,(R (R Z7187 u13 13) u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7224 u111 111),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z4954 u79 79) u91 91),(R (R Z7729 u64 64) u110 110),(R u53 Z1032 53)⟩,⟨Z1949,Z5986,Z1949,Z1949⟩,⟨(R u57 Z2917 57),Z6831,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4154,(R (R Z7329 u13 13) u111 111),(R u65 Z214 65)⟩,⟨Z1176,(R (R (R Z5195 u32 32) u90 90) u96 96),(R (R (R Z7841 u64 64) u104 104) u111 111),Z1176⟩,⟨Z2210,(R Z6266 u13 13),Z2210,Z2210⟩,⟨Z3095,Z6915,Z3095,Z3095⟩⟩,⟨⟨Z452,(R (R (R Z4449 u32 32) u96 96) u115 115),(R Z7440 u110 110),Z452⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5495 u91 91),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6532 u64 64),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3357,(R Z7025 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z724,(R (R Z4745 u78 78) u79 79),(R Z7596 u64 64),Z724⟩,⟨(R Z1734 u42 42),Z5657,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2742 117),Z6741,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3596,(R Z7125 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R Z7244 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1096,(R (R (R Z4987 u32 32) u79 79) u96 96),(R (R Z7756 u104 104) u111 111),Z1096⟩,⟨Z2003,(R Z6086 u110 110),Z2003,Z2003⟩,⟨(R u121 Z2937 121),Z6851,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4222,(R Z7353 u13 13),(R Z279 u78 78)⟩,⟨Z1215,Z5288,Z1215,Z1215⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6326 u104 104),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6937,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z546,(R (R Z4468 u32 32) u96 96),Z7466,Z546⟩,⟨Z1487,Z5573,Z1487,Z1487⟩,⟨Z2602,(R Z6626 u64 64),Z2602,Z2602⟩,⟨Z3420,Z7046,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4810 u78 78) u91 91),(R Z7648 u110 110),(R u65 Z851 65)⟩,⟨Z1813,Z5717,Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z6759,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3683,(R Z7146 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3988 u78 78) u90 90),Z7263,(R u4 Z146 4)⟩,⟨Z1117,(R Z5026 u79 79),(R (R Z7791 u110 110) u111 111),Z1117⟩,⟨(R Z2055 u48 48),(R Z6146 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2974 121),(R Z6875 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z334,(R Z4306 u90 90),(R (R (R Z7387 u13 13) u64 64) u104 104),Z334⟩,⟨Z1290,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1290,Z1290⟩,⟨Z2297,Z6402,Z2297,Z2297⟩,⟨Z3231,(R Z6976 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u68 Z586 68),Z4530,Z7491,(R u68 Z586 68)⟩,⟨Z1520,(R (R Z5606 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2673,(R Z6680 u111 111),Z2673,Z2673⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩,⟨⟨Z935,(R Z4850 u78 78),(R Z7679 u111 111),Z935⟩,⟨(R u68 Z1848 68),Z5749,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),Z6782,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3732,(R Z7172 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z7289 u64 64) u110 110),(R u68 Z167 68)⟩,⟨Z1134,(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z7817 u64 64),Z1134⟩,⟨(R u106 Z2176 106),(R Z6220 u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3026 121),Z6896,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4362 u91 91),Z7412,(R u68 Z377 68)⟩,⟨Z1364,(R Z5428 u91 91),Z1364,Z1364⟩,⟨Z2413,(R Z6470 u104 104),Z2413,Z2413⟩,⟨Z3292,(R Z6998 u111 111),Z3292,Z3292⟩⟩,⟨⟨Z667,Z4683,(R Z7540 u104 104),Z667⟩,⟨Z1571,(R (R Z5639 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u53 Z2721 53),Z6721,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3564,Z7098,Z3564,Z3564⟩⟩,⟨⟨(R u4 Z987 4),(R Z4891 u78 78),(R Z7701 u110 110),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z5854 u115 115),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2880 u64 64),(R Z6805 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3784,Z7193,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,Z7200,(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R Z4902 u78 78),(R Z7712 u104 104),(R u68 Z1004 68)⟩,⟨Z1925,Z5860,Z1925,Z1925⟩,⟨Z2898,Z6819,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z172 68),(R Z4088 u79 79),(R Z7296 u13 13),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z5123 u32 32) u96 96),(R Z7824 u111 111),Z1151⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6234 u13 13),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3072,Z6902,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4423 u32 32) u96 96),Z7424,(R u65 Z418 65)⟩,⟨Z1397,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1397,Z1397⟩,⟨Z2418,Z6494,Z2418,Z2418⟩,⟨(R u112 Z3302 112),(R Z7008 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z672,(R Z4695 u115 115),(R (R Z7565 u64 64) u111 111),Z672⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5644 u32 32) u96 96) u115 115),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2726 53),Z6729,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3575,Z7109,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,Z7230,(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z4967 u79 79),(R Z7737 u110 110),(R u117 Z1062 117)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6022,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2926 57),Z6837,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z243,Z4174,(R (R Z7337 u13 13) u104 104),Z243⟩,⟨Z1182,(R (R Z5236 u32 32) u96 96),(R (R Z7849 u110 110) u111 111),Z1182⟩,⟨Z2225,(R (R Z6282 u13 13) u111 111),Z2225,Z2225⟩,⟨Z3100,(R Z6922 u13 13),Z3100,Z3100⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4454 u32 32) u96 96),(R Z7449 u110 110),(R u106 Z470 106)⟩,⟨Z1469,(R (R Z5512 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,(R Z7032 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z758,(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z7617 u64 64),Z758⟩,⟨(R u106 Z1746 106),Z5662,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2748 117),Z6746,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3633,Z7132,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,Z7249,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1102,(R Z4994 u79 79),(R Z7762 u64 64),Z1102⟩,⟨(R Z2026 u104 104),Z6102,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2943 121),Z6858,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z302,(R (R Z4254 u90 90) u91 91),(R (R Z7366 u13 13) u110 110),Z302⟩,⟨(R Z1230 u96 96),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2271 106),(R Z6346 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3180 u64 64),Z6944,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4490,(R (R Z7475 u104 104) u110 110),(R u4 Z557 4)⟩,⟨Z1499,(R (R Z5592 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2611,(R Z6642 u111 111),Z2611,Z2611⟩,⟨Z3456,(R Z7052 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z885,(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z7656 u110 110),Z885⟩,⟨Z1818,Z5723,Z1818,Z1818⟩,⟨(R u117 Z2782 117),(R Z6767 u13 13),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3692,Z7156,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4002 u78 78),(R Z7274 u110 110),(R u4 Z156 4)⟩,⟨Z1122,(R Z5034 u79 79),(R Z7797 u104 104),Z1122⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6170 u13 13),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2999,(R (R Z6882 u64 64) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z345 4),(R Z4322 u91 91),(R (R Z7393 u13 13) u110 110),(R u4 Z345 4)⟩,⟨Z1302,(R Z5370 u90 90),Z1302,Z1302⟩,⟨(R Z2321 u13 13),(R Z6425 u104 104),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3237,Z6982,Z3237,Z3237⟩⟩,⟨⟨Z644,Z4598,Z7504,Z644⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5621 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2684,(R (R Z6698 u64 64) u110 110),Z2684,Z2684⟩,⟨Z3503,(R Z7076 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z4858 u78 78),(R Z7685 u111 111),(R (R Z967 u91 91) u115 115)⟩,⟨(R u68 Z1864 68),Z5794,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z6789 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3739,(R Z7178 u13 13),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7209 u104 104),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R Z4933 u79 79),(R (R Z7719 u104 104) u110 110),(R u68 Z1012 68)⟩,⟨Z1935,(R Z5866 u115 115),Z1935,Z1935⟩,⟨Z2907,Z6824,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z176 1),Z4122,(R (R Z7303 u13 13) u110 110),(R u1 Z176 1)⟩,⟨Z1160,Z5134,(R Z7832 u64 64),Z1160⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6246 u13 13),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3076,Z6907,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4434 u32 32) u96 96),(R Z7428 u104 104),(R u65 Z427 65)⟩,⟨Z1409,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1409,Z1409⟩,⟨(R Z2425 u48 48),Z6506,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3331,(R Z7015 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z711,Z4714,Z7576,Z711⟩,⟨(R u1 Z1663 1),(R (R Z5648 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),Z6733,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3585,Z7116,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7236,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z4977 u79 79),(R Z7747 u64 64),(R u117 Z1069 117)⟩,⟨Z1978,Z6034,Z1978,Z1978⟩,⟨(R u121 Z2930 121),(R Z6842 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z251,Z4182,(R Z7343 u13 13),Z251⟩,⟨(R Z1203 u32 32),(R (R Z5243 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2237 u111 111),Z6298,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3104,(R (R Z6928 u13 13) u110 110),Z3104,Z3104⟩⟩,⟨⟨Z514,(R (R Z4460 u32 32) u96 96),(R Z7455 u104 104),Z514⟩,⟨(R Z1473 u13 13),(R (R Z5517 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2581,(R Z6600 u64 64),Z2581,Z2581⟩,⟨Z3386,(R Z7036 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R Z7637 u104 104),(R (R Z784 u32 32) u48 48)⟩,⟨Z1761,(R Z5693 u115 115),Z1761,Z1761⟩,⟨(R u53 Z2754 53),Z6750,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3642,(R Z7136 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3943,(R Z7253 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R Z5001 u79 79),(R Z7766 u111 111),Z1107⟩,⟨Z2031,Z6118,Z2031,Z2031⟩,⟨(R u57 Z2947 57),(R Z6862 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z317,(R (R (R Z4263 u32 32) u90 90) u96 96),(R (R Z7373 u13 13) u110 110),Z317⟩,⟨(R Z1234 u96 96),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6366,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3199,Z6960,Z3199,Z3199⟩⟩,⟨⟨(R u4 Z564 4),Z4498,(R (R Z7483 u110 110) u111 111),(R u4 Z564 4)⟩,⟨Z1507,(R (R Z5597 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2639,(R (R Z6658 u104 104) u110 110),Z2639,Z2639⟩,⟨Z3469,(R Z7058 u13 13),Z3469,Z3469⟩⟩,⟨⟨Z897,(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z7663 u110 110),Z897⟩,⟨(R u4 Z1828 4),Z5730,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2786 117),(R Z6772 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3719,(R (R Z7162 u64 64) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4018 u78 78),(R (R Z7279 u104 104) u110 110),(R u68 Z160 68)⟩,⟨Z1126,(R (R Z5050 u79 79) u115 115),(R (R Z7805 u104 104) u111 111),Z1126⟩,⟨(R u121 Z2123 121),Z6190,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3003 57),Z6886,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4336 u91 91),(R (R Z7397 u13 13) u64 64),(R u4 Z352 4)⟩,⟨Z1313,(R Z5404 u90 90),Z1313,Z1313⟩,⟨(R Z2346 u110 110),Z6442,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3255,(R Z6988 u110 110),Z3255,Z3255⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4626,Z7512,(R (R Z648 u78 78) u79 79)⟩,⟨Z1564,(R (R Z5626 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2710,(R Z6710 u64 64),Z2710,Z2710⟩,⟨Z3534,(R Z7081 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z973 4),(R Z4872 u78 78),(R Z7691 u104 104),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z5813,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2835 117),Z6794,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3763,(R (R Z7184 u13 13) u110 110),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z7220,(R u1 Z17 1)⟩,⟨Z1018,(R (R Z4940 u79 79) u90 90),(R Z7724 u111 111),Z1018⟩,⟨Z1945,Z5958,Z1945,Z1945⟩,⟨(R Z2911 u104 104),(R Z6828 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4138 u32 32) u96 96),(R (R Z7316 u13 13) u110 110),(R u65 Z208 65)⟩,⟨Z1167,Z5168,(R (R Z7838 u104 104) u110 110),Z1167⟩,⟨Z2196,(R Z6258 u13 13),Z2196,Z2196⟩,⟨Z3087,Z6912,Z3087,Z3087⟩⟩,⟨⟨Z436,(R (R Z4445 u32 32) u96 96),Z7434,Z436⟩,⟨(R Z1420 u32 32),(R Z5452 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z6521 u111 111),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3352,(R Z7022 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z715,(R (R Z4739 u78 78) u79 79),Z7586,Z715⟩,⟨(R u65 Z1700 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),Z6738,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3593,(R Z7122 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,Z7241,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R (R Z4983 u32 32) u79 79) u96 96),(R Z7751 u111 111),Z1088⟩,⟨Z1995,Z6070,Z1995,Z1995⟩,⟨(R u121 Z2934 121),Z6846,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z270,(R (R Z4202 u32 32) u96 96),(R (R Z7349 u13 13) u110 110),Z270⟩,⟨(R Z1208 u32 32),Z5259,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2241 u111 111),Z6314,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6934,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4465 u32 32) u96 96),(R Z7460 u64 64),(R Z543 u91 91)⟩,⟨Z1481,Z5538,Z1481,Z1481⟩,⟨Z2598,(R Z6614 u110 110),Z2598,Z2598⟩,⟨Z3415,Z7042,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z7645,(R u65 Z843 65)⟩,⟨Z1788,(R Z5699 u115 115),Z1788,Z1788⟩,⟨(R u53 Z2758 53),Z6755,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3671,(R Z7142 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z3984 u78 78),(R Z7259 u104 104),(R u4 Z143 4)⟩,⟨Z1114,(R Z5011 u79 79),(R (R Z7784 u104 104) u111 111),Z1114⟩,⟨Z2046,Z6134,Z2046,Z2046⟩,⟨(R u57 Z2953 57),(R Z6872 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z330,(R Z4290 u90 90),(R Z7381 u13 13),Z330⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5347 u32 32) u90 90) u96 96) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2287 112),(R Z6386 u110 110),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3208 u110 110),Z6969,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z580 68),Z4506,(R (R Z7487 u64 64) u111 111),(R u68 Z580 68)⟩,⟨Z1517,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1517,Z1517⟩,⟨Z2669,(R (R Z6672 u64 64) u104 104),Z2669,Z2669⟩,⟨Z3475,(R (R Z7065 u13 13) u111 111),Z3475,Z3475⟩⟩,⟨⟨(R Z914 u90 90),(R Z4838 u78 78),(R (R Z7674 u104 104) u110 110),(R Z914 u90 90)⟩,⟨(R u4 Z1836 4),Z5740,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2805,(R (R Z6776 u13 13) u111 111),Z2805,Z2805⟩,⟨Z3727,(R Z7168 u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4038 u78 78),(R Z7283 u110 110),(R u68 Z164 68)⟩,⟨Z1130,(R (R Z5060 u32 32) u96 96),(R (R Z7812 u110 110) u111 111),Z1130⟩,⟨(R u106 Z2164 106),(R Z6210 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3013 57),Z6892,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4350 u91 91) u115 115),(R Z7408 u111 111),(R u68 Z366 68)⟩,⟨Z1353,(R Z5412 u90 90),Z1353,Z1353⟩,⟨Z2358,Z6456,Z2358,Z2358⟩,⟨(R Z3261 u111 111),Z6992,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z664,Z4678,(R Z7528 u111 111),Z664⟩,⟨Z1568,(R (R Z5630 u32 32) u96 96),Z1568,Z1568⟩,⟨(R Z2716 u115 115),Z6716,(R Z2716 u115 115),(R Z2716 u115 115)⟩,⟨Z3547,(R Z7089 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z982 4),(R Z4882 u78 78),(R Z7696 u64 64),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5834,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),(R Z6800 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3780,Z7190,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R Z7226 u64 64),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R (R Z4958 u79 79) u91 91),(R Z7730 u111 111),(R u53 Z1038 53)⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨(R u57 Z2918 57),(R Z6833 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4158,(R (R Z7331 u13 13) u64 64),(R u65 Z218 65)⟩,⟨Z1177,(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z7842 u64 64) u104 104),Z1177⟩,⟨Z2212,(R (R Z6270 u13 13) u104 104),Z2212,Z2212⟩,⟨Z3096,(R Z6916 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z461,(R (R (R Z4450 u32 32) u96 96) u115 115),(R Z7441 u111 111),Z461⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5504 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6538,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,⟨Z3359,(R (R Z7026 u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z725,(R (R (R Z4746 u78 78) u79 79) u115 115),(R Z7599 u104 104),Z725⟩,⟨Z1735,(R Z5658 u115 115),Z1735,Z1735⟩,⟨(R u117 Z2743 117),(R Z6742 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3603,Z7126,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R Z7245 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z7757 u104 104),Z1097⟩,⟨Z2016,(R Z6089 u111 111),Z2016,Z2016⟩,⟨(R u121 Z2938 121),(R Z6852 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4230,(R (R Z7358 u13 13) u110 110),(R Z280 u78 78)⟩,⟨Z1218,Z5308,Z1218,Z1218⟩,⟨(R Z2266 u42 42),Z6330,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6939,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4470,(R Z7468 u104 104),(R u4 Z548 4)⟩,⟨Z1495,Z5583,Z1495,Z1495⟩,⟨Z2607,(R Z6628 u64 64),Z2607,Z2607⟩,⟨Z3422,(R Z7047 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z859,(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z7649 u111 111),Z859⟩,⟨(R Z1814 u115 115),Z5719,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2762 53),(R Z6760 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3684,(R Z7148 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7264 u64 64),(R u4 Z147 4)⟩,⟨Z1118,(R Z5027 u79 79),(R Z7792 u110 110),Z1118⟩,⟨(R Z2056 u48 48),(R Z6154 u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6876,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4317 u32 32) u91 91) u96 96),(R (R Z7388 u13 13) u110 110),(R u4 Z335 4)⟩,⟨Z1293,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1293,Z1293⟩,⟨Z2316,Z6410,Z2316,Z2316⟩,⟨(R Z3232 u64 64),(R Z6978 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4538,Z7492,(R u68 Z587 68)⟩,⟨(R Z1521 u32 32),(R (R Z5607 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2677,Z6682,Z2677,Z2677⟩,⟨Z3493,Z7071,Z3493,Z3493⟩⟩,⟨⟨Z938,(R Z4853 u78 78),(R Z7681 u64 64),Z938⟩,⟨(R u68 Z1853 68),Z5751,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),Z6783,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3733,(R Z7173 u13 13),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z7290 u111 111),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5102 u32 32) u96 96),(R Z7818 u104 104),Z1135⟩,⟨(R u106 Z2177 106),(R Z6222 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3028 121),(R Z6898 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4368 u91 91),(R Z7417 u104 104),(R Z384 u104 104)⟩,⟨Z1365,(R Z5429 u91 91),Z1365,Z1365⟩,⟨Z2414,(R Z6478 u110 110),Z2414,Z2414⟩,⟨(R u112 Z3293 112),Z6999,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z668,Z4686,(R Z7546 u104 104),Z668⟩,⟨Z1572,(R (R Z5640 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u53 Z2722 53),Z6722,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,(R Z7104 u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4894 u78 78) u115 115),(R Z7702 u111 111),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),(R Z5855 u115 115),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2881 u64 64),Z6806,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3786,(R Z7196 u104 104),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29912 ok29912)
