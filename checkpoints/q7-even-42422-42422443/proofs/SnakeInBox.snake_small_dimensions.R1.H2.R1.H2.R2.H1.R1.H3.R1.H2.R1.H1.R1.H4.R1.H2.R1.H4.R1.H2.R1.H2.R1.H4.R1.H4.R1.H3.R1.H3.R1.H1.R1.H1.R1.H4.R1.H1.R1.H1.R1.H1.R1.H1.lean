import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31163 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 1153035864956862502) (lf 90117)) (node (lf 1400875) (lf 9371720695450234617886) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 139651802185806) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 140750105968652) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812062219) (lf 1089564) (lf 118759873036376) (lf 1812062219)) (node (lf 105015105872015) (lf 1144001175227400222) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080978823360086160) (lf 1144016568389992506) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 792721505279934484) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 15435874309) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308765289616048152) (lf 113261375242286) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14765670602) (lf 126451891093588) (lf 14765670602) (lf 14765670602)) (node (lf 140754603131118) (lf 1153025968278323222) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 105014031999119) (lf 98962489376796) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 7600977391653600460852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 1022424879901212728) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 990888685782925360) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3309929) (lf 7674737344151785357360) (lf 1204363)) (node (lf 26941055131661) (lf 102265185058846) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 15301640288) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 1153002877996924942) (lf 17114718415) (lf 17114718415))) (node (node (lf 7527046280383705464964) (lf 963864887317676076) (lf 8117540277710028996676) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 113261241024556) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 1135019264605585484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 7969822183543728963604) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171548823) (lf 112159246516300) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366643826858) (lf 918829987938271278) (lf 103366643826858) (lf 103366643826858)) (node (lf 69825498701911) (lf 9298239994716249522262) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 107762877497370) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 102261024309276) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 98962489638964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404901) (lf 17181728956) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473723) (lf 120958896832604) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3424627) (lf 103366441812024) (lf 188423)) (node (lf 103915460010125) (lf 7600977379558972555294) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 138554572243056) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 990879888481943566) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7600842263877932630150) (lf 95666438078510) (lf 1153040265822011472) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 8855355984270085161004) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 963883575726997582) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 8117504222524730900500) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393367) (lf 1144031962157006934) (lf 12416393367) (lf 12416393367)) (node (lf 8523341871) (lf 1135002771931168814) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 103364025933844) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260687) (lf 114361826410522) (lf 3260687) (lf 3260687))) (node (node (lf 1368103) (lf 117653516222492) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9371972909123995729972) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 666609716973174796) (lf 1958125) (lf 1958125)) (node (lf 3211591) (lf 140750777221190) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 1153049060304551992) (lf 79791760605869320014184452)) (node (lf 61027123585063) (lf 1035914782559600670) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412305) (lf 927843785873408058) (lf 53331750412305) (lf 53331750412305)) (node (lf 958515) (lf 8117459183229922230286) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 98964099989511) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 9371909854331165917228) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769429) (lf 9298239990318203011150) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304224653501) (lf 855771900197453846) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1279072873654419468) (lf 783720896249823260) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 21475344440) (lf 113261777895476) (lf 21475344440) (lf 21475344440)) (node (lf 134705812644037) (lf 124809335013468) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391773) (lf 120952588042266) (lf 3391773) (lf 3391773))) (node (node (lf 3825541157) (lf 125352379449372) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 87970326233100) (lf 7315693613) (lf 7315693613)) (node (lf 3473749) (lf 7010555471708161441828) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 846777896827027504) (lf 286731)) (node (lf 3959775243) (lf 7895990176750040891422) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 15435874388) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 855760901323079692) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 125353251864604) (lf 17181409374) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 783720898799976492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 7896134317226884448332) (lf 1761491) (lf 1761491)) (node (lf 8389599349) (lf 936836693356052500) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840616371656237060) (lf 1089656) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716906541208) (lf 125356003328046) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057749) (lf 138546787582036) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204243271870) (lf 1153035863883120662) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 104464276177038) (lf 688156) (lf 104464276177038) (lf 104464276177038)) (node (lf 125907840311491) (lf 8855355988668131672116) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1022438074040942648) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 103366442352696) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3441003) (lf 936845485825196080) (lf 1597587)) (node (lf 97318390292645) (lf 117658348077086) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 16912449632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 7969669057857863204878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863667727) (lf 94566926450732) (lf 7969930297422576746566) (lf 43433863667727)) (node (lf 132503030849709) (lf 125355869110316) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 9298122895628379537484) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 936852086518841364) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139100906021037) (lf 7896134300734210031662) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 9372081014206750490710) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 10738188314) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 112156629106716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1135006070466052148) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 140751447810128) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375425) (lf 972881983854805054) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3375481) (lf 8117450199120411656248) (lf 1237127)) (node (lf 8707709976289488486564) (lf 9298077834343338311710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 139654889193596) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419314353) (lf 846767998940528654) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1140973581) (lf 837768495663366196) (lf 140751447769168) (lf 1140973581)) (node (lf 1482805) (lf 8855364991469339918380) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 1144027563506171982) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1040507) (lf 1153040261795479572) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 69823216607263) (lf 963865985822670894) (lf 69823216607263) (lf 69823216607263)) (node (lf 843875) (lf 140752723279892) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 17181409306) (lf 3227925) (lf 3227925))) (node (node (lf 127005338427555) (lf 131948912214044) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 113262180548666) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 87970325676044) (lf 1958091) (lf 1958091)) (node (lf 3195211) (lf 140751448309840) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1253509) (lf 3359103) (lf 990896384243367998) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 8486466131094915432478) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 1080966172667183162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 972855591146553358) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1080958476622889004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 1035945568885194836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153060609204256988) (lf 87970997321750) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 52228882915351) (lf 94563637493788) (lf 52228882915351) (lf 52228882915351)) (node (lf 4765294659) (lf 125356405981236) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022418281489170468) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 828752502127525924) (lf 3178789) (lf 3178789))) (node (node (lf 7046897705) (lf 131949449314332) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 131955086458956) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 846773496364531724) (lf 16175177957) (lf 16175177957)) (node (lf 3408215) (lf 8117396144929766834212) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 936852088397889584) (lf 548899)) (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 17046683732) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 7969930265536739541004) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 10604290078) (lf 1153035866567475262) (lf 42334217805837)) (node (lf 1450033) (lf 783720901215895596) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8855365009061525962828) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 140748226986004) (lf 8389566565) (lf 8389566565))) (node (node (lf 98966046916740) (lf 17046741118) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104751532957909034) (lf 138550143057966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725987057693) (lf 117655798022230) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304291885296) (lf 990874387702579222) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805821584) (lf 15435874332) (lf 10805821584) (lf 10805821584)) (node (lf 1026932878448541828) (lf 927840484922605620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 107764756799556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 972878685319921720) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3408241) (lf 1153040263674527792) (lf 172037)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 15301804132) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488242360368) (lf 972855590743392270) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 96216999387275) (lf 1144008872278605868) (lf 972886377472131142) (lf 96216999387275)) (node (lf 1080961229026328744) (lf 138550008840236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775720983) (lf 112158239883340) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 140750106034196) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 131950321729620) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198964) (lf 8855364992568851546158) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364353055) (lf 9371981942711529554020) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326217) (lf 103365904564250) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 1144026463994478620) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 963869284357554228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 140751984681048) (lf 893027) (lf 893027)) (node (lf 3522881) (lf 936856485370658884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598023) (lf 3473785) (lf 936849883871707192) (lf 598023)) (node (lf 8707709976289488437388) (lf 927828391100006430) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416623758) (lf 8855355991966666555450) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014896) (lf 7010591488410552565774) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5435957261) (lf 98961684070407) (lf 1153042465382170712) (lf 5435957261)) (node (lf 101716973740197) (lf 1080958476085788716) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270018969750) (lf 9298122896727891165262) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1711436586065756268) (lf 87970996764694) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 32437673631771) (lf 126452763656294) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200551768223) (lf 1080959575597514798) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892579) (lf 124805711134758) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 104459913379866) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583082487942) (lf 117655797940252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 125356808634426) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 140746883809292) (lf 1663147) (lf 1663147)) (node (lf 3539277) (lf 140751985180760) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1384593) (lf 3473791) (lf 972886383780364358) (lf 1384593)) (node (lf 97318524510351) (lf 86869472444446) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 963872581281824826) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023669) (lf 140747018584078) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1089620) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 6862999539014284247086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564376728) (lf 1144031961552699476) (lf 14564376728) (lf 14564376728)) (node (lf 2089087) (lf 1153018271696814102) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 94566053412892) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624729795) (lf 138550545711156) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1044959919126413348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 140748495519780) (lf 3309861) (lf 3309861))) (node (node (lf 15637749927) (lf 1144052852273938460) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 13825114190) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 846777894411108364) (lf 16980484325) (lf 16980484325)) (node (lf 3277145) (lf 1153042461892509732) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1044938479454978096) (lf 1335429)) (node (lf 12550758563) (lf 7896017198347805163550) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 131955757547606) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194287) (lf 1153040261258608652) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835723) (lf 11543814188) (lf 990896377935134782) (lf 112711552835723)) (node (lf 3288719377) (lf 7527082324569524437036) (lf 3288719377) (lf 3288719377)) (node (lf 51133264076821) (lf 963882476215369804) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 8117360107336654782484) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 1080966174076698682) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276715) (lf 9371783754641110941742) (lf 105015911276715) (lf 105015911276715)) (node (lf 68725718491165) (lf 1035945570093285462) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195139) (lf 96767761055770) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 17046683676) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 927840487338524724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 124809066807384) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 140749837697080) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3506545) (lf 1153049059767681072) (lf 1220741)) (node (lf 130304007577765) (lf 7527109338470707314718) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 15436021862) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419363505) (lf 103364831592462) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113811198697611) (lf 963865986829303854) (lf 140750776680518) (lf 113811198697611)) (node (lf 1466419) (lf 837764096744439852) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 9298239989218691383372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654554501334) (lf 855765299369590804) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 5972893717) (lf 1035945570965700694) (lf 5972893717) (lf 5972893717)) (node (lf 4228341807) (lf 95663954755630) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 103363623280654) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260685) (lf 855785088431357978) (lf 3260685) (lf 3260685))) (node (node (lf 125906229502117) (lf 1080977167783411740) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1035926877187604532) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 720654015100207116) (lf 909355) (lf 909355)) (node (lf 3227973) (lf 936857584882286662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598033) (lf 3219847) (lf 1153040264211398712) (lf 598033)) (node (lf 26941189316623) (lf 9298086841542593069086) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 927843783457488954) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818463007429755056) (lf 140750105985038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11879456911) (lf 1026919680013271092) (lf 1153049062720471132) (lf 11879456911)) (node (lf 103916265447573) (lf 963864884700430380) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882133) (lf 1135020364117311566) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436585663037532) (lf 140747554897942) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 51129237069845) (lf 139646433427461) (lf 51129237069845) (lf 51129237069845)) (node (lf 1144019321196232862) (lf 9298239972726016966702) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 15235252384) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 140751447654426) (lf 3326231) (lf 3326231))) (node (node (lf 3288670247) (lf 138546787385372) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 138550948364346) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 855771899526365196) (lf 7584194637) (lf 7584194637)) (node (lf 3244369) (lf 17181179998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646761) (lf 8926461959) (lf 114361826525264) (lf 1646761)) (node (lf 105015240155279) (lf 8855473070163815612446) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579089) (lf 9371909862027747311674) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 828743699054936084) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1089632) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 810743596881182766) (lf 8120639541) (lf 8120639541)) (node (lf 14832787659) (lf 138546787385428) (lf 14832787659) (lf 14832787659)) (node (lf 14093884496544365527102) (lf 891816090379272214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777367054) (lf 95663954444316) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 55531042021443) (lf 7896044232040197341236) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 124807187660848) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 828759099197292592) (lf 3227943) (lf 3227943))) (node (node (lf 12416589993) (lf 7527046288075924013086) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 126457662455886) (lf 1663115) (lf 1663115)) (node (lf 16980484269) (lf 936852085981970444) (lf 16980484269) (lf 16980484269)) (node (lf 3375457) (lf 972880884745830438) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 8117540261217354580006) (lf 155655)) (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 14362001492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 7674701295563557027852) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 1105948) (lf 1044953873423073368) (lf 9597722763)) (node (lf 131403384938639) (lf 9372080983420424912926) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823225868432) (lf 9372026955618059157562) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 828750302298963988) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 15436128358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 11677630510) (lf 101716906541208) (lf 101716906541208)) (node (lf 1720522) (lf 1144040757645852756) (lf 1720522) (lf 1720522)) (node (lf 1153061708850118846) (lf 1153030366324899862) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 87971601760398) (lf 12482723868) (lf 87971601760398) (lf 87971601760398)) (node (lf 97926681115941660810297348) (lf 918833285667848244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 96767761432624) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3342697) (lf 1153030368069730352) (lf 1335435)) (node (lf 26941055082509) (lf 112160789856286) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 15435874400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 720658413281001486) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891447050372) (lf 94567060471852) (lf 972885277960503364) (lf 918828891447050372)) (node (lf 91882494582086001678942224) (lf 11543412780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974708232082422267924) (lf 1144026463994544204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 138554908639412) (lf 8117396136133673811988) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 118208171532435) (lf 112158239719429) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466155454634) (lf 8855355985369596788782) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690001951) (lf 9372026971011221946454) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 114359947362330) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 1080966172666970140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 1026919677798547508) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 1022435875822960708) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 12617777246) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3473779) (lf 140750106329144) (lf 319495)) (node (lf 130304812884133) (lf 918821191845249054) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 139654083887216) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347121) (lf 87970460450830) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7600842271574581174406) (lf 95666572296238) (lf 990906273539784784) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 918828890037256236) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 113256140800078) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543862660726840) (lf 1153035863748902932) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563877015) (lf 125351037239303) (lf 14563877015) (lf 14563877015)) (node (lf 8523341855) (lf 1144009971320127534) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 124807187431444) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 118759872987162) (lf 3326223) (lf 3326223))) (node (node (lf 10846892702916925472774) (lf 6443139100) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 9372026952319524274228) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 1153002877862707212) (lf 1941707) (lf 1941707)) (node (lf 3260743) (lf 972891879459455056) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187975) (lf 3473789) (lf 882809993186279486) (lf 1187975)) (node (lf 91276186993368266130636814) (lf 86869472346142) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418185) (lf 9298086856935755857978) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 1153030365788028942) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1135006071070359604) (lf 11879587985) (lf 11879587985)) (node (lf 134702859460757) (lf 1080958476085887020) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287332377) (lf 1144027563506466894) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224522429) (lf 891800697216483350) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1302559) (lf 11543085084) (lf 1302559) (lf 1302559)) (node (lf 21475344432) (lf 12080283700) (lf 21475344432) (lf 21475344432)) (node (lf 134705812644005) (lf 15235022942) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490077) (lf 140752253059098) (lf 3490077) (lf 3490077))) (node (node (lf 7046766629) (lf 1144039658134208540) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 13690994764) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 140748226920460) (lf 8389501005) (lf 8389501005)) (node (lf 3490133) (lf 1153018272636338212) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 8560118009296671146032) (lf 548875)) (node (lf 11745468587) (lf 8486285987109820284958) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 16107044948) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 1153025967607234572) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 131950321729564) (lf 140753059151976) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 7895990184446622285868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 927853679867445324) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 972865490375082004) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 16912449541) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416516248) (lf 126455514972206) (lf 12416516248) (lf 12416516248)) (node (lf 53332555767837) (lf 139646433427540) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304359002353) (lf 8117540252421261557782) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88521290481808) (lf 14362001436) (lf 88521290481808) (lf 88521290481808)) (node (lf 918844288368394372) (lf 918833288083767348) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1044959920468590648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 855785095008075832) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1153035865627951152) (lf 1597603)) (node (lf 103915728511147) (lf 10603986974) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 17046683744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 8117243010447808053262) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81604190059559036492267526) (lf 1135001672419213317) (lf 8117504250012521594950) (lf 81604190059559036492267526)) (node (lf 132503030833321) (lf 126455380754476) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721043) (lf 9371909871923351961676) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147479) (lf 972880883537870868) (lf 8121147479) (lf 8121147479))) (node (node (lf 963857191877664902) (lf 8926265428) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 139100905971885) (lf 927837187193028654) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418639) (lf 1144040757645852768) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 17181179930) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 1080976068271767580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1144013269855010868) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080992019110232232) (lf 140751448006736) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408193) (lf 990896382364319806) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3408249) (lf 7969885253729721565240) (lf 1368199)) (node (lf 8707655931444491223180) (lf 9371864810638310735902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 7600977394952135344186) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132506789224625) (lf 1153012773601722382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 918833288956182580) (lf 1153049061915164752) (lf 3288473615)) (node (lf 31339638464533) (lf 927836089292013612) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 963883576398102606) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007675) (lf 990873288190951444) (lf 1007675) (lf 1007675))) (node (node (lf 12416458905) (lf 125353252028516) (lf 12416458905) (lf 12416458905)) (node (lf 105015911243935) (lf 9298122879135705120814) (lf 105015911243935) (lf 105015911243935)) (node (lf 811075) (lf 103364160151574) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 936853181466918938) (lf 3277077) (lf 3277077))) (node (node (lf 783718705347707014) (lf 8053751836) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 12482936890) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 828739301008424972) (lf 1958059) (lf 1958059)) (node (lf 3391821) (lf 990910676015480920) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1384581) (lf 3383707) (lf 104466221875262) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 963857189729648670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 102262635135034) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 1153040261392826382) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9298239971626505338924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048106303450790821912) (lf 1080981565829988436) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153060609204256956) (lf 140748227002390) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 34636696870927) (lf 963864884028997660) (lf 34636696870927) (lf 34636696870927)) (node (lf 13356277955) (lf 126455917625396) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 103365099675684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 936838893184614436) (lf 3195173) (lf 3195173))) (node (node (lf 11342766245) (lf 1135039055815114780) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 13691191372) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 7969786150348663422988) (lf 16980517101) (lf 16980517101)) (node (lf 3424599) (lf 1153022670682914852) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 972880885416919088) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 6862999530218191224862) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 14362083414) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194343) (lf 8117504218126684389388) (lf 16175194343) (lf 16175194343))) (node (node (lf 80999653353768227677749252) (lf 10604306462) (lf 8117540274411494113342) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 9297942734051098345516) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 927853681478058060) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 6789140490831622602772) (lf 8389566549) (lf 8389566549))) (node (node (lf 98966248267908) (lf 17046683655) (lf 98966248267908) (lf 98966248267908)) (node (lf 11585104751532957909018) (lf 139649654702126) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556749) (lf 1135024762163822678) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249059056) (lf 1153042460952985622) (lf 17249059056) (lf 17249059056))) (node (node (lf 88521290481808) (lf 16107044892) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026932878649892996) (lf 7896134304032744914996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 108864268427334) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 990893083829436472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3441009) (lf 990888681353740336) (lf 303109)) (node (lf 103915460059277) (lf 10604183582) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 138553766936676) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 990869989521309710) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 96217938927759) (lf 11678031918) (lf 8560262136579375169606) (lf 96217938927759)) (node (lf 1080961229026328720) (lf 139649520484396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1135019264605683788) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 7674701299961603538964) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 8926462036) (lf 3825410071) (lf 3825410071)) (node (lf 138551150198956) (lf 927837188803641390) (lf 138551150198956) (lf 138551150198956)) (node (lf 12913288357932668928030) (lf 9298240003512342544486) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178765) (lf 990888681219162138) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 113255335444508) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 140752723837016) (lf 892971) (lf 892971)) (node (lf 3547567) (lf 972885282389688388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204805) (lf 3506553) (lf 1153035866164822072) (lf 204805)) (node (lf 1433647) (lf 8486430102297896402974) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 918836586618650682) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8892402629997261095088) (lf 1153022669206519822) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 98965106884660) (lf 1044953867785846872) (lf 5436219409)) (node (lf 101716973740181) (lf 94566053740588) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 9371909873022863589454) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436586065756252) (lf 828744798566563862) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 85231410240267290920763402) (lf 131949449314309) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844126878) (lf 95665565466670) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859779) (lf 124806382223408) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 140750239547418) (lf 3227927) (lf 3227927))) (node (node (lf 1035923583015338118) (lf 125351037239324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 126456320278586) (lf 15638012103) (lf 15638012103)) (node (lf 1071986468854513834) (lf 792721504743063564) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3440975) (lf 120957017243740) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646737) (lf 3506559) (lf 108864268386374) (lf 1646737)) (node (lf 105015240155303) (lf 1134993975838244894) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595529) (lf 8855401027962940342330) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007267) (lf 1153049057485979662) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 1106004) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 7600869301964008489006) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 125351037239380) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 7010591492808599076886) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52228882882575) (lf 1135001672419213340) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161600707) (lf 139650057355316) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 140752723410980) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 972868789715271718) (lf 3326245) (lf 3326245))) (node (node (lf 11879653541) (lf 6420241643651337650206) (lf 11879653541) (lf 11879653541)) (node (lf 1695947) (lf 117661569302606) (lf 1695947) (lf 1695947)) (node (lf 15906676941) (lf 7969822179145682452492) (lf 15906676941) (lf 15906676941)) (node (lf 3342681) (lf 846773498109362214) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 140750106263600) (lf 1138823)) (node (lf 12550758539) (lf 810734800788160542) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 14362280022) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 990868890144440332) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 837764097616855084) (lf 1153042463637340222) (lf 112711552868493)) (node (lf 7583703087) (lf 7896017206044386557996) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 112156629172300) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 1153018271562596372) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256777027746147745798) (lf 102263507845178) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855787295844221098) (lf 7600977388355065577518) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16980353229) (lf 9298194958719975735382) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 101165807632410) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 918836583665713180) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9298086853637220974644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 120958896332892) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 104466222415934) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3539313) (lf 936852088934760504) (lf 1351813)) (node (lf 103915728511117) (lf 7600896314765679738910) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 138553901154406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191877809) (lf 891800696679612430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113811198828687) (lf 1026916381478387758) (lf 8117540284307098763344) (lf 113811198828687)) (node (lf 3959857203) (lf 918828887621337132) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1135019264605880396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 1153025968144105492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5973155865) (lf 117655797940229) (lf 5973155865) (lf 5973155865)) (node (lf 4228341791) (lf 1026916379263664174) (lf 4228341791) (lf 4228341791)) (node (lf 53332555800657) (lf 140752723230734) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162383) (lf 972878680487821338) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 113257751363612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 1080962874132398132) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 720657313635139596) (lf 811051) (lf 811051)) (node (lf 3260741) (lf 972886381901316166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 3375485) (lf 990893079400251448) (lf 335897)) (node (lf 34637904994319) (lf 9371873817837565493278) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523155985) (lf 7896134307331279798330) (lf 44535523155985) (lf 44535523155985)) (node (lf 974965) (lf 855762000834707470) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 1080962875541815348) (lf 140753058463838) (lf 14026940559)) (node (lf 101716973625493) (lf 8855401020266358947884) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1144027563506270286) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719069) (lf 792721505414152214) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237069837) (lf 139646903238776) (lf 51129237069837) (lf 51129237069837)) (node (lf 139650795946142) (lf 9372026949020989390894) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076773038304280644) (lf 124807724400708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162395) (lf 990910671452045338) (lf 3162395) (lf 3162395))) (node (node (lf 3825541159) (lf 139646433230876) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 139650460008506) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 936836692819181580) (lf 7584194605) (lf 7584194605)) (node (lf 3375445) (lf 140753058922600) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7379454317793767374980) (lf 94566925828124) (lf 1044949475376562256) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 9298194927933650157598) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080978823360118984) (lf 1026922976333529146) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023635) (lf 990873288056193044) (lf 2023635) (lf 2023635))) (node (node (lf 945853788350218387) (lf 1106016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 66524279119913) (lf 9371756733043346669614) (lf 66524279119913) (lf 66524279119913)) (node (lf 14765670602) (lf 139646433230932) (lf 14765670602) (lf 14765670602)) (node (lf 115457101795695841518534718) (lf 972880883672088598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357582479) (lf 12080021532) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042054213) (lf 837768493180338228) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 936845486160740400) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 103365905481776) (lf 3260711) (lf 3260711))) (node (node (lf 15637815465) (lf 7600833264370896437278) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 131955220676686) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 972880883000999948) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 1044938478783889446) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548871) (lf 3539297) (lf 1153042462026727462) (lf 548871)) (node (lf 3959791659) (lf 7600842271570151194654) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 786516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 7969849200743446724620) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 102263507337244) (lf 140751985410136) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 95669054717996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1144016568390189114) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 103364831641620) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83418980732527781374738436) (lf 16107217008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416614568) (lf 117659421818926) (lf 12416614568) (lf 12416614568)) (node (lf 1810525) (lf 131949449314388) (lf 1810525) (lf 1810525)) (node (lf 140754603131070) (lf 7969930271034297679894) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 104464343359638) (lf 13690830876) (lf 104464343359638) (lf 104464343359638)) (node (lf 97926681115943860034904068) (lf 7896125296833490157620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 972878681226281016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 1044931881311469616) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3359083) (lf 7969930285327948841008) (lf 1597579)) (node (lf 11068532859376786292772) (lf 113260301500446) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 16107044960) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040714415) (lf 6124994650483552600078) (lf 16040714415) (lf 16040714415))) (node (node (lf 918828891648401540) (lf 1026915281966759980) (lf 8560262135479863541828) (lf 918828891648401540)) (node (lf 97318524526761) (lf 117659287601196) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726246480931749908) (lf 8855401037858544992332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 8560117993903508357140) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 112159112495180) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399665325) (lf 918829989548884014) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 1135024762164019286) (lf 69825498701903) (lf 69825498701903)) (node (lf 3383707) (lf 118757993938970) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 102262634922012) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1080962874132299828) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 1022435876628267088) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522875) (lf 127555966599272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3539315) (lf 855785090578890808) (lf 581639)) (node (lf 130303739076749) (lf 8855355976573503766558) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 16912449656) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 140748226936846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574514024582) (lf 1144009971790233646) (lf 8560280156475442823248) (lf 7600842271574514024582)) (node (lf 12550824099) (lf 9298077842039919706156) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 113257751412814) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496542763149099064) (lf 8117540251321749930004) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805780629) (lf 126452763508832) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 963865984212058158) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401323098192) (lf 1022435872601735188) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178773) (lf 120958896275482) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 125351037141020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 1144013269855305780) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 720658413146783756) (lf 1941675) (lf 1941675)) (node (lf 3293511) (lf 990906277968969808) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253511) (lf 3506557) (lf 936853188714823742) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1144001175227105310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 9371873833230728282170) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 8117504219226196017166) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 14027071633) (lf 14027071633)) (node (lf 134702322458773) (lf 94566053838892) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865737) (lf 9372081009808703979598) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664395965) (lf 972865490509299734) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 17044242358287) (lf 918828887084204060) (lf 17044242358287) (lf 17044242358287)) (node (lf 21475295280) (lf 117659824472116) (lf 21475295280) (lf 21475295280)) (node (lf 128108474179749) (lf 127558583844968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522845) (lf 17180639258) (lf 3522845) (lf 3522845))) (node (node (lf 3825606697) (lf 1080990361923141660) (lf 3825606697) (lf 3825606697)) (node (lf 5167996995) (lf 125358016593996) (lf 5167996995) (lf 5167996995)) (node (lf 8389500973) (lf 6789140486433576091660) (lf 8389500973) (lf 8389500973)) (node (lf 3539285) (lf 846777896021721124) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 1153022671488221232) (lf 286739)) (node (lf 11611234467) (lf 8855220868584682405918) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 983124) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 8117450174931155845132) (lf 8523735119) (lf 8523735119))) (node (node (lf 909820592747806859) (lf 8926461980) (lf 891817186132803646) (lf 909820592747806859)) (node (lf 8781505959783715618958) (lf 783720899605282860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 8412643151291691417676) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 990879888884596756) (lf 8121131093) (lf 8121131093))) (node (node (lf 83572884127876) (lf 16912523388) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716906541208) (lf 131953073193006) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057741) (lf 1144052852273938516) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304291885296) (lf 972859989193064470) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88521290481808) (lf 786460) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 140752723574840) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211569) (lf 882806692772347960) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8117540266714912718896) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 125354929586206) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 126459138850916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 1153003977508569102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370651179753903570950) (lf 1135001673023848492) (lf 8560226107782356140102) (lf 81605370651179753903570950)) (node (lf 132503030833297) (lf 131952938975276) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1026932871938179148) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 990895282047385620) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191810515078) (lf 125353251864660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916332548268) (lf 8412643134799017001006) (lf 103916332548268) (lf 103916332548268)) (node (lf 52232641437727) (lf 139646433427552) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260681) (lf 990882084149297178) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 112158239719452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 963869282746941492) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992018976014504) (lf 1022438076188426328) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3440961) (lf 104464342827070) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 3424633) (lf 7969930289725995352120) (lf 1630343)) (node (lf 8707709976289488486540) (lf 927828390294700062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 7896125300132025040954) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419117745) (lf 846773496498749454) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5435957263) (lf 98961684070405) (lf 990910671586295896) (lf 5435957263)) (node (lf 11363716797751741530148) (lf 9371873825534146887724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108004270019068054) (lf 8855401038958056620110) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 1153042460818767892) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 125352379449351) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866543) (lf 9371909855430677545006) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 12617277466) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 972881979022753818) (lf 3326229) (lf 3326229))) (node (node (lf 8486285992611741450374) (lf 139646433132572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 117660227125306) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 990868890009681932) (lf 1859787) (lf 1859787)) (node (lf 3457357) (lf 118757993988184) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646725) (lf 3408255) (lf 140750240579646) (lf 1646725)) (node (lf 97318524510375) (lf 9371909846634584522782) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858317001) (lf 1135009369000935482) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 990869989656068110) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 13691297868) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 9372026947921477763116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 117655797940308) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153060609204125884) (lf 1153012774138593302) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52228882915343) (lf 94564442800156) (lf 52228882915343) (lf 52228882915343)) (node (lf 13624713411) (lf 131953475846196) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 124807187562532) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 972867690203643940) (lf 3227941) (lf 3227941))) (node (node (lf 11879653543) (lf 1144046255204073500) (lf 11879653543) (lf 11879653543)) (node (lf 1679563) (lf 138552156323916) (lf 1679563) (lf 1679563)) (node (lf 16175177933) (lf 8117360102938608271372) (lf 16175177933) (lf 16175177933)) (node (lf 3178841) (lf 140750106165284) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 990895283926433840) (lf 1138821)) (node (lf 12550791339) (lf 7527082316872943042590) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 125358687682646) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 1153035863212032012) (lf 17114734831) (lf 17114734831))) (node (node (lf 81000833945388945089052676) (lf 783720902088310828) (lf 8560262132181328658494) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 9371729710346070769708) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369429) (lf 9298086866831360507980) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 1153012774004375572) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 837765193840148526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51132995575837) (lf 1144031961552781398) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249042672) (lf 140747555454998) (lf 17249042672) (lf 17249042672))) (node (node (lf 10805772432) (lf 983068) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 927840485727911988) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 114361826566224) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522869) (lf 101165807943736) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3457393) (lf 1153042462697816112) (lf 565253)) (node (lf 103915728511141) (lf 138549069316126) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 139653278580836) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363561) (lf 140747018027022) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 113810124972175) (lf 11678048302) (lf 1153040265150922822) (lf 113810124972175)) (node (lf 1080961229026295952) (lf 7896044227642150830124) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232641372183) (lf 1144026463994642508) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 7969849205141493235732) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 8053751815) (lf 5972893719) (lf 5972893719)) (node (lf 138551150149804) (lf 9298086850338686091310) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690051161) (lf 9372081028500401651824) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195149) (lf 140749299908634) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 963883575726948380) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093574) (lf 9371909858729212428340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 1044959922884509788) (lf 909411) (lf 909411)) (node (lf 3178821) (lf 990899680899203140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204817) (lf 3539321) (lf 8117540271112959230008) (lf 204817)) (node (lf 26941189349391) (lf 8855364983772758523934) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 9298077849736501100602) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 855787292823371790) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9731956877) (lf 963869285364187188) (lf 140751984640088) (lf 9731956877)) (node (lf 103915996995749) (lf 1135001672419541036) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 1026933971449806926) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690716) (lf 972859988789903382) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10404098780955983101962) (lf 131949449314311) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 139650796044462) (lf 1135002771931267118) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 124806919094328) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 990899676335603738) (lf 3277079) (lf 3277079))) (node (node (lf 1384489) (lf 131948912312348) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 131953878499386) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 828750301762093068) (lf 7584194661) (lf 7584194661)) (node (lf 3457359) (lf 1044956070567280732) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384601) (lf 3539327) (lf 140750777450566) (lf 1384601)) (node (lf 97318524477583) (lf 1144001175227203614) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595473) (lf 963872582892437562) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 720658413683654676) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 14362386518) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 810743596075876398) (lf 3825639465) (lf 3825639465)) (node (lf 119311374549144) (lf 131948912312404) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529086) (lf 7969822184643240591382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52231030431767) (lf 1144008871808172060) (lf 52231030431767) (lf 52231030431767)) (node (lf 14161633475) (lf 7600896326860307644468) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 103365233893414) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 990883188224786470) (lf 3162407) (lf 3162407))) (node (node (lf 12416524453) (lf 94568603549726) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 13825212494) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 8117396131735627300876) (lf 15906676909) (lf 15906676909)) (node (lf 3277151) (lf 1153018272770555942) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 7969849220534656024624) (lf 1204359)) (node (lf 6862972516324592599178) (lf 8855247890182446678046) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 138552827412566) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1153042460281896972) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 918828890909671468) (lf 140750239809598) (lf 774698310208405636)) (node (lf 7583703085) (lf 102266124582956) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 1026932871938080844) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 846777894947979284) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777031044682629126) (lf 1135009369605242938) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466222637234) (lf 918829987132964910) (lf 104466222637234) (lf 104466222637234)) (node (lf 16913244364) (lf 9371981935014948159574) (lf 16913244364) (lf 16913244364)) (node (lf 3326211) (lf 12617777178) (lf 3326211) (lf 3326211))) (node (node (lf 11476967587) (lf 927843783054671900) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9371873829932193398836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 12617277534) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 114361827065936) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3359091) (lf 972880885953790008) (lf 1613957)) (node (lf 130304812916909) (lf 837756398552432670) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 139653412798566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 936836692953399310) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6420178585566483398790) (lf 1035923580733145134) (lf 972891875030270032) (lf 6420178585566483398790)) (node (lf 3959840787) (lf 7896125292435443646508) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 1144026463994839116) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164312) (lf 8117450179329202356244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893333) (lf 117655797940231) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 1080959575597416494) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600517712) (lf 124805308383252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 990893079265738778) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 1135020364117164060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 1135006070466150452) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 6051198665889813790732) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 990900780410830918) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 3391869) (lf 1153042463234687032) (lf 598041)) (node (lf 34637770743847) (lf 963857187447930910) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412361) (lf 927843784262795322) (lf 53331750412361) (lf 53331750412361)) (node (lf 958563) (lf 1153025967741452302) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1080962875676033076) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 963864886311043116) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 9298194954321929224270) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719037) (lf 828750302433181718) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 10603446300) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228325425) (lf 1144009971320422446) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 124808529707088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244315) (lf 118753564753946) (lf 3244315) (lf 3244315))) (node (node (lf 7046766631) (lf 1035953265466703900) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 113263388508236) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 972865489838211084) (lf 8389501029) (lf 8389501029)) (node (lf 3391829) (lf 8560036937906308562980) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006739467) (lf 95666437472284) (lf 140751448539216) (lf 1006739467)) (node (lf 131403519221903) (lf 9298239963929923944478) (lf 131403519221903) (lf 131403519221903)) (node (lf 941365585509941392) (lf 1080966172667281466) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 81370168901652) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 15301910628) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 102266258800686) (lf 8120639529) (lf 8120639529)) (node (lf 1802450) (lf 1035953265466703956) (lf 1802450) (lf 1802450)) (node (lf 141304358953151) (lf 103364160110614) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014166282391) (lf 918833285130780700) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042086981) (lf 8855274923874838855732) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 103366441852984) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 936845490254381104) (lf 3309863) (lf 3309863))) (node (node (lf 15637881001) (lf 7895981169550786134046) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 13825409102) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 990895281510514700) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 140750106181670) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155659) (lf 3375461) (lf 140748629196838) (lf 155659)) (node (lf 3959808043) (lf 783713202218582046) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 15301640276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 8117423153333391573004) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 8926167068) (lf 140752253845596) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 7600842279266732589100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 927853679062138956) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 855771900063236116) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 16107233392) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416614552) (lf 11677728814) (lf 12416614552) (lf 12416614552)) (node (lf 53332555767885) (lf 1144046255204073556) (lf 53332555767885) (lf 53332555767885)) (node (lf 140754603065534) (lf 8117504223624242528278) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 104464343359630) (lf 13825064988) (lf 104464343359630) (lf 104464343359630)) (node (lf 125907571876035) (lf 918833286473154612) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 1022435875017654328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 140749300826160) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3391851) (lf 8117504237917893689392) (lf 1335443)) (node (lf 11068532859376786292748) (lf 10603888670) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 983136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 6789077437138304417806) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 1080958477495304236) (lf 1153040265016705092) (lf 1171471)) (node (lf 97318524526737) (lf 11543511084) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400518164) (lf 963882478497087564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817079) (lf 1153022669609173012) (lf 8523817079) (lf 8523817079))) (node (node (lf 7895918115861830975622) (lf 112158239719431) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021045) (lf 927837186387722286) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689936415) (lf 1144031961552978006) (lf 53332689936415) (lf 53332689936415)) (node (lf 3178761) (lf 120957017227290) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 927853678659469340) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 98964100251700) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461608) (lf 1044959922079203408) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 17181409440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3252619) (lf 7969876246530466807864) (lf 1171591)) (node (lf 6936768500368374268044) (lf 918821193455861790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 17046683768) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 1153011674090078222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 12080685108) (lf 1153042464845299792) (lf 1187857)) (node (lf 12550824083) (lf 7896134299634698403884) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1135020364117213262) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 8560262109091584475156) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 8053850119) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705567) (lf 8855401021365870575662) (lf 69823216705567) (lf 69823216705567)) (node (lf 827491) (lf 1044959918052671508) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 12617236506) (lf 3195157) (lf 3195157))) (node (node (lf 10847144904496058220550) (lf 126450682986524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 112162668904506) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 8117243009348296425484) (lf 1958115) (lf 1958115)) (node (lf 3342663) (lf 114359947477072) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187973) (lf 3539325) (lf 972881985733853246) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 963857188119035934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 963872580610719802) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 1153035863346249742) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1144013270459334708) (lf 14027202705) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 1144008871808598060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426865689) (lf 1026938369496236116) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104127525053) (lf 990879889018814486) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 34636696870935) (lf 927836086473162780) (lf 34636696870935) (lf 34636696870935)) (node (lf 1597507) (lf 12080382004) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 17181728928) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359007) (lf 140753058463770) (lf 3359007) (lf 3359007))) (node (node (lf 7046832169) (lf 126451891093532) (lf 7046832169) (lf 7046832169)) (node (lf 12175202411205714526218) (lf 126457528238156) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315497005) (lf 7231862344203410636812) (lf 7315497005) (lf 7315497005)) (node (lf 3359063) (lf 7231952429390097743908) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 855787295105073200) (lf 548883)) (node (lf 12550774955) (lf 783713204634501150) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 16912449620) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 8117459182130410602508) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 139646903238684) (lf 936853182406590526) (lf 1155085)) (node (lf 8781505959233624260750) (lf 8486285994806401679404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728707) (lf 8486430127586663841868) (lf 1728707) (lf 1728707)) (node (lf 8121131061) (lf 87970863104020) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 16912449543) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 11677925422) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 1026938369496318038) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249059068) (lf 1153040261929697302) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805821592) (lf 15301640220) (lf 10805821592) (lf 10805821592)) (node (lf 1026930679425286276) (lf 9371864822732938641460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 104466221916222) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 936849888300892216) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106501) (lf 3375473) (lf 972874282844225584) (lf 106501)) (node (lf 103915460059301) (lf 126454441230366) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 131956697071716) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 87970459893774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370723245044590043142) (lf 1135001672419213319) (lf 1153035867104346182) (lf 81605370723245044590043142)) (node (lf 797232803100295312) (lf 11543707692) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317923927) (lf 1080976068271931468) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800663) (lf 103364025892884) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 125351037140999) (lf 1253401) (lf 1253401)) (node (lf 1135011022429913260) (lf 8486430111093989425198) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418591) (lf 1144052852273938528) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293449) (lf 990883183660941338) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 1135019264605519900) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 8855401024664405458996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 1044959922616074328) (lf 909421) (lf 909421)) (node (lf 3473729) (lf 140750240350270) (lf 3473729) (lf 3473729)))) (node (node (node (lf 204807) (lf 3449251) (lf 8117504242315940200504) (lf 204807)) (node (lf 8707709974640019669132) (lf 7896134291938117009438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656526) (lf 918836585008037946) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014928) (lf 1153018271159943182) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3288473613) (lf 98964972666932) (lf 8560280160873489334360) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 963864884029325356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076770979996205891734) (lf 963883578008715342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347548) (lf 140747421237268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14564139161) (lf 1080990363332509798) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866527) (lf 1035923578652721198) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876195) (lf 124805576917028) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 990896377800671258) (lf 3162391) (lf 3162391))) (node (node (lf 1035920284480454790) (lf 117654187327516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 12483035194) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 76972122390540) (lf 1859755) (lf 1859755)) (node (lf 3490125) (lf 1044953871544025176) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253521) (lf 3441023) (lf 140750643232836) (lf 1253521)) (node (lf 105015240155307) (lf 1080950779504492574) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595533) (lf 1144016568389894202) (lf 132505178595533) (lf 132505178595533)) (node (lf 111830139851395718072385586) (lf 1153042460416114702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 13825515598) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564376776) (lf 1135024762163740756) (lf 14564376776) (lf 14564376776)) (node (lf 1139544861982818492) (lf 7674638250666331865110) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 52231030431771) (lf 1080958476085461020) (lf 52231030431771) (lf 52231030431771)) (node (lf 14161584323) (lf 12080578612) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 1022435873675477028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260709) (lf 990882088713158692) (lf 3260709) (lf 3260709))) (node (node (lf 12416524455) (lf 139646433427484) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 139651667968076) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 1153018271025725452) (lf 16175177901) (lf 16175177901)) (node (lf 3211609) (lf 972867685774458916) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 103365904941104) (lf 1204357)) (node (lf 11745452171) (lf 7600869293167915466782) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 126458199326806) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194319) (lf 8117540246923703418892) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017446539126980612) (lf 810742499852582956) (lf 1153040264614051902) (lf 81000834017446539126980612)) (node (lf 3288719401) (lf 98967589650476) (lf 3288719401) (lf 3288719401)) (node (lf 51133264076869) (lf 9371873843126332932172) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564565) (lf 846773496901402644) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256524826167014998022) (lf 1026922978548154426) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105016045559979) (lf 7896044228741662457902) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718556701) (lf 1026938370838528086) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 1153049058022850582) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 16912449564) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 8855364995867386429492) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 118759873077336) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 1044936279357980728) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3482023) (lf 140749300285488) (lf 1155205)) (node (lf 97318390243469) (lf 139648580960286) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104534031) (lf 131956831289446) (lf 52232104534031) (lf 52232104534031)) (node (lf 141303419363537) (lf 828750301896310798) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 113810124955787) (lf 95666437783598) (lf 990900775981645894) (lf 113810124955787)) (node (lf 1080961228892078224) (lf 8412553061706957799468) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151174) (lf 9371981929517390020684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 8117423157731438084116) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 138546787287047) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 963865983540953134) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 103363489062924) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244301) (lf 103366441500698) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 113256140750876) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 1026919677798645812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 140753059471464) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 140750643003460) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335889) (lf 3187075) (lf 972878680890736696) (lf 335889)) (node (lf 34637904994343) (lf 927828392710619166) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 9371864826031473524794) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464106941382832) (lf 972880883135217678) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805715087) (lf 98964972765236) (lf 1153049062452035672) (lf 10805715087)) (node (lf 103916265447589) (lf 1144008871808499756) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 113257751511118) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 990874387567820822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 138547391594616) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044446) (lf 9371972905825460846638) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876069) (lf 12617777251) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 990906273405468698) (lf 3293463) (lf 3293463))) (node (node (lf 2751782949) (lf 8053850140) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 12483231802) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 103364831576076) (lf 8389533805) (lf 8389533805)) (node (lf 3178833) (lf 140752253616220) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646745) (lf 8926167047) (lf 972891881338503248) (lf 1646745)) (node (lf 131403519221927) (lf 9371972897029367824414) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579145) (lf 9298122885732774887482) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 87970862546964) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 14362001415) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 7896017207143898185774) (lf 3825639449) (lf 3825639449)) (node (lf 14564262040) (lf 8053850196) (lf 14564262040) (lf 14564262040)) (node (lf 14093884496544902398014) (lf 1153022669743390742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52231030431759) (lf 11677319196) (lf 52231030431759) (lf 52231030431759)) (node (lf 1613893) (lf 837768492375031860) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 103365904982064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211559) (lf 140748629737510) (lf 3211559) (lf 3211559))) (node (node (lf 15637749925) (lf 6862963501421172195358) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 125358150811726) (lf 1663171) (lf 1663171)) (node (lf 16980484301) (lf 1153022669072302092) (lf 16980484301) (lf 16980484301)) (node (lf 3318163) (lf 1153022670817132582) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 1153029268558086192) (lf 1597575)) (node (lf 1417261) (lf 9371756724247253647390) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 139652339056726) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 140746884366348) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 94566926155820) (lf 1153030369411907652) (lf 918813498284261508)) (node (lf 7583703081) (lf 112161729380396) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632900) (lf 112158239785036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 7231952420594004721684) (lf 16980549813) (lf 16980549813))) (node (node (lf 118207768879251) (lf 112159112298572) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466222637226) (lf 7896125293534955274286) (lf 104466222637226) (lf 104466222637226)) (node (lf 53332690001999) (lf 1080981566367072342) (lf 53332690001999) (lf 53332690001999)) (node (lf 3416479) (lf 104464342564890) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 102260219002908) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 963869282075836468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 127555966140515) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 118759873577048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3391859) (lf 990895284463304760) (lf 122887)) (node (lf 130304007577741) (lf 837756400163045406) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 16107110512) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 972865489972428814) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600770206283894702214) (lf 1080959577006932014) (lf 8560262142076933308496) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 918828888426643500) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 9372081008709192351820) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 1153029266679037972) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780631) (lf 1135024762902249558) (lf 10805780631) (lf 10805780631)) (node (lf 4228243487) (lf 95665565368366) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 1022418280415428628) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 140749836845082) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 1144027563506122780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 1144013269855109172) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 6789068428839538032652) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 108862389338182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 3416479) (lf 140749837156408) (lf 598057)) (node (lf 34637770711055) (lf 86867861733406) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 8855364999165921312826) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 1153029266276384782) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 98964972961844) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 9298122878036193493036) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 9371981930616901648462) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224653533) (lf 103364831658006) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1279072873654468620) (lf 1134993975837704220) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926021652528) (lf 102266661453876) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076771388835266596) (lf 124809066578008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277083) (lf 140751984590874) (lf 3277083) (lf 3277083))) (node (node (lf 3288670245) (lf 1080989262411497500) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 13690896460) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 990879888347725836) (lf 7315693645) (lf 7315693645)) (node (lf 3424597) (lf 846773497975144484) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1812045835) (lf 98964972404764) (lf 990910677894529112) (lf 1812045835)) (node (lf 105015105904783) (lf 9372026940224896368670) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080978823360118928) (lf 102262635233338) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859795) (lf 140747420680212) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 15301927012) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 112161863598126) (lf 8120639513) (lf 8120639513)) (node (lf 1802442) (lf 125352379449428) (lf 1802442) (lf 1802442)) (node (lf 141304358887615) (lf 140750106050582) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282383) (lf 927840484519739420) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 9371783757939645825076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 124807187726392) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326247) (lf 972874287273410608) (lf 3326247) (lf 3326247))) (node (node (lf 8560118009301034123428) (lf 774706005379743774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140421) (lf 138552290541646) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 103363489021964) (lf 7584211047) (lf 7584211047)) (node (lf 3473761) (lf 8117504232420335550502) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p31163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fb475882cb208543b68768360a4b31d6c0a946d38d8e1b4a87fc20721fd45ce11585d290d33a446f181571e551b46368917310d11f5641b87d4a4af375c0ab8f1ca4ab12f43425251834e4942166c2bb0599494e01b803b0552082c12552518d32151c2f0829304061574112880b109e1e0a922c2932489493e2e58654a47348e4030524d806e00ec32885cb0495492e309858a9f2f00ec01e8f691f2e15647c65249a2561ea2923c507223949161018264902b147488447d3902a213c3e9480d906e203239dc03f10ae1cec05652438c0e15da395c8470e560182910d22100c14906405884f10c148fe0a0807aa47b1fb43a7c8570e9d48ee0a5922a907f217c41f866e8e8f21643a352398e6a1ca291bc0eb023148d60a18124a4670ecc229523185762dc2420c84f108219ba917c33d17b11cd642c8734a45b0534915c0e300f548a6072807aa44f1cd442c8750a44b0ddc24f52238fb61282910c72b108e1f623b6c8470ed9487e06d807aa43b43b41af521b85521864145521989120dcc1d752178c420fcc90ac7090cf613ea903c4ff09fa172490352138a22150236ac5e50da9484616382c507d546a631191a88fd7213c3f5520f81ce01ea3d2c7b30f49205e41b8816a41b0a4c133486990d21e6c37ac6c90dea199c188520ba256216a904c503240f19ec384520581ce120c901c079056d48062ed9186a3ff217c3fd457b8a9215ea8fec6ad0c0e1bca8fdc5cd0cfe14028fcc3970aed44a628785e7012244a28fbc5a703f20c328fac09106fa101a8f9c46f089947c61ec807aa3df17ac389475b90ae1d6a2bfc57f00c143862e88219043643823ccc7f70f3147b61a68706a3d7160c2d447258e4a1e028f4c5ed0c9d479e30086f2905720ac2df51e58c2a1c028f1c5ef07e646d28f0c6b50e01477e34182c5058e468e8d185028e3f1c7c42e51dd88b218ba8edc2150ba5476610a834d0c46475e384867d064547561f491d38176113a8e8cfd3239f1b8c7ec512787f2449c8e646f98d921be28e6c21b0641472e03980770319472630686f8a38f063c7ec51c58c2a1c1a8e1c6c70bca0a4c36a91c186c646fe42e885f0f55200630b915a8e431c8440051bd86461a0c27e51ab89ae12e2278c5e523561bca277c4ef00ee13c28ddc34f0e110ace0fd82ae85630acc03882b0a3731b1c36a51b78b9243da268c5ef0669132e268867b099546d630b85d2a3670fd41f8802c8d9f1b24367918123631b2435686070de946be2a8861d075a1adc2c851ad87d2463236cc6930db146ae8c086d4a3530d3438151a783e207ac2b548258e4a20942df51a58dae16fc42d886b1049468e1fc83f700590fae1f783eb0059468619485f90491467e14e862ca33b45fc437519b8aa6155401651998d5e14ac379519790c61f3641b87cca32b176c22c83e3012210128c9c62d2323217442f8830a31f43ac417518d8bf6456a8c5c60123131b2437a5187853a18ba8c2c54f0d3a17c42b551838a9e17d48ad5181a2e621a28b8c6c9040645c28bfc84f102945f6101829504c90c1e18385be8af70e5c2bd517186820a4c37d917104c945ee2eb91798d8e1b428bbc487096d1bce36486f2a2eb1154315517390d6216a3c5c8370f1545c63c5883710e145be0e5861f039d1cb602581cb0c3e44fa2bfc82d0e5909de025857f04ee0732178c03b03d6066c0df42e785ce19dc178516d81c606528b5c04b03da09cc0e5409d806e08ec04e5169891213f28b3c0f501e61a128b2c2bf0635458e30c80a5013a17b404382170ba5458601c814700f545362c183d3229916162a885850ba5457e0cd81bca2bb01341b883e9075d456e10785d2a2b318741f485d2a297082c8a5514d809645328abc04b03de01ea8aac3530c460d5a8a9c009000207840d45151841617ec8a7c3ed0ba545360e7802b0765452e30f8288a29301341e9807aa28f3f6c3148fc8a28b0b5c1815143806e02723b5c8590ed544fe0f5913ea283052c0c9513f8096066c0e7513d809607b40e8513b80c20e6439387bf90ae1efa89cc5f10d3a1baa89bc3dd00f516c62d886d710b61c943cd883d062216ec33745b18b6216cc33783111082213c3cf513581e20442899c48709ae12da898c62508a544be24490f90a0644b61fb83b0a25721ac3cd447fa21e14f223dc47b00e611fa894c45707c61012893c6830a05449610c821b03230644281512388ae1502890c29306c5447e0c282790305447626b853c8ad3153c2b4511b8ea6211c39f511987da140288bc5f707da1bbc88ac6750a01444e1028314a22321d43d8c3630e471c8c3d8510fa1d61fe2886c18f1f45442e36a85b306210e261c4802ca2131224883c3f309f544161f98502a2031a542f286d0862714a436481510a224404392885b0da6196c33086f70626440e436879d90be1e72880c6c90f3621a418986670ded43fe15d8310a1fb115c29e50fb87b216aa3ebc73b10ae1f5a87cc3f321ef122428148278b7e21b4183c85f104d0c161838075060943d634485e30da143ce26e86ab21e31a3c17c86c0a1df0a4c307834106be1bd4876c7a921d721ac43450e98122375a873c6830641439624484faa1c7141c24f50e18a02064624784910059063e0c7806f0321437e1b883b6a1bb147c1f183970875169e0378075056d16962d280790b4d) (ReplayFast.packedGroup 6 0x15c2971c20f22c94b860429142a59f1a9c96752df835e092296ec3ad08914b6e34986af09ae4b66965853ea4cf28c46129267238d4b5e1a191c8a5ab0dbc1c552d38d66186c38052d18bca45e2967c3430ded4b3626e853ea5971fec3fc871f21d64b2636b85af0de54b1e1be85df0d2e121c24f87e10fb620343f3855b096e4afe2c983950b11469e2c4858f0b82187c8d392bf03954b162c984d50d794b0e8c09178a5831f8c43252bf833615aa95ec2f920b14aee1b583aea46f14349408457246e219295cc5df09ae1a5c243850706fa127c20187cd0fc102c610b80b105154ade0f881caa56b0b4c08752b38b92140a958c39508914abe1bf87a700c14ab642386bd25572044424528f8be24a3a954cbfb21f23062953c71f109546961f191a4a54b115c86452a38d16165c35f52a183fa16aa94fc28b051a084c0e7431b842a0c6a94ec3f322164a6e33d8502a533165c8fcc5df23f14a5e0dc82e8a1c70df426b84870d2e438a94ac7190e794a4e08d92918e9e1c72947c69d0ad14a362e186e8a5170fa422452898c464782943c6230e0d4a162ad9283893e1f8c40752818a1a49fe2f186d6a4eb17dc28d86e8907b115c41e52678a52148c2938c4318322fec921c62123c148ee072818ca46f1c8429e511d8a1244728dbc6b5236e1c028d2c6c7040e4692919c68d09c21af28fcc37d0ab545f62fc82b0a2e3137435e516383f616aa8a2c0d9018544be101882288971724225511386d60eca885c6210e0143fe2cb86bca1df1c5c38e50dd89b21af2278c6c709e116c636385b090d71b1c885485f808e49d242cc54f24cd215e00d9232909f00dc8b1484d8d9243ba423c6b123f12116307917090870134897483d8c12437241bc6cb21fd20d60209236905b1524921482b83f248ea414c6cb22251b5636386d4903f18148be4113806e044a40ec1f522890c5636583148ab7151c2ad41038062040a2bbc5490aed06ae01981aa835b00cc0d641a9806606a21c0c03507010dfe01a837e870700d41c14097805e025a049c02f0125025601780948237010408d41198082046208ec0410239045e0208116820f00c408340ab807e02aa056c03f015902be01f80ae838b010c0e241c78086071a0e1c043038504260188108870b00d41c24105806204121cdc04507350e76022839c873301141cc43a1808a0e821cfc045073d1bde36486f68af315242bc476190be1d823e5c85f0f951f7642f87dc9013217c404472f90d61cba408c86b10211f9e43587e68ecf21ac3b347bb905a1eea3bdc82d0ef51dbe416876e8e7320b439c4803905a207a3a0c82d0e811f0e41687c28f73211c40e47b3908e1ee23bcc8470ef11d4e42387528e93211c3a447958f661e523c3c7b30f0d1d963d987648fc7200c3f147cf90061f3a3b1c8030ec5208e41b882a904320dc41a480b909e21323c9c84f0f251f7e42787de8f7b213c40547a78f4e1ef23fbc7a710451fce3d387f28f8f1e9c3e347c98fee20823c7c7f70f1d1df63fb877c8ee31fdc3b843e790b20f9a38cc8590e311ede42c87b68e2f215c38b477590ae1dd2337c8450cdd1cc6421866e8e5f20f433745bf905216fa1f3c7c907cd018639880608e531cbc03047278e52018238ec72700c1004e38e80128e371c6c00947198e32004a93ec37d0bbe1a5c203808f049e06942af527b90ea1bea8e4c6c923910c4636583108daf1b1c36b50f58d8e43d237dc6c90df515762a3855c8abf151c2af512d809a44b2931c5ef24c548d60249234a49715449254f5588de3d52930c5ed24c148660269218a437082c90d51ed8c4647b213bc1ed04ed1cb60f5872ca2df012c8b7409d81be02728d3c54f234d468610791a0a33318348cc515f83d6457a8a6c1f12299072e02581ca839b012c0e641cf8096073a0e9c04b03a50ece02683b2876f01341db43b1809a0ec21d7c04d075d0ed602683b4a1bf013486f41d1809607420dec03b0379445e28d9116814700dc051409f806e027a0d1c5550345044601c8110821b00e408640c1808e0302062c047018916462a88590a26b00e489a41278092049a094c049025104b6024812c8257012409540c3808e030a05ec047017902fe02380be814300dc05040a5806e0292087c039021d04960248124a4f300e4089456b8a9e15aa2b7c54f0add163e2a8858e8b1b15442c6458b8aa2162a2c4c5510b1106ee01d81ba837f00ec0df438d807a0e321c5c03d07150e4601e8390871f00f41c74393807a0e4a880c6c7220115b62a7856c8ae3153c2b8526f808e49ba929c5ef24a549de26e90d48e2f1c5c0095275817a02245acc08b0ba52bae81c90310d764032549caeb05360a745494aeb96b20a4c57543738766154c1b98684a4e7173c10d82190d0a49c6245848d005949be06d843f011602fa936c3ed0a0549ae2f081a7044949a602684caa4cf15542e781bf049549961f184570879498e156925e9a371ab43578d1a99b33364292852119a1336666c852b1a2548ce01283f52465423e0a68194a11b053c1814f558c2e3af61f4844e9cb7396c8478433211939067938ee702ca3902706cebd1eaa055c70652618c2e11bc32a525f8c2e11d432a51ffa1d6201a3cdc207068a1e6a42ed1ff10b91e6e30786d18d8e1b42392c7250f35497634885dd22f11e1641b8784a4b7)) (q (ReplayFast.packedGroup 6 0x3943138481281701dc0ca5409a256501e3d48360a80b432486dc62921b5500e03c807109011ec63d8883aa80305b479541ab835616540e353ff81e204329fec0e3056a01d40ca53fb81ba423a9fcc14d032a01cc27b51938bae464a9fbc0e709024fd603c82b4a7e7175c9f8c69522f14fbe2e185d104914fb62fc869f0ddd4fae206841b0ba54fa61f68428a7cf110406053e58eea07129f1c0eb02094f862b181bea7bf07ac0e553dd898204a29edc5830b554f662b2838ea7af104c1c553d581da055c08247f58e821fd29e9c7131f5d4f460cb81c6a79f1cd439e53cd82064dcc08c53cb86d60e2a9e4c0ef02aa04643a9875ca78f020c06a80be8deb43ac89586f4a78b1eac3d4879d21d61bd29e1c6cb2782208c3d088710de94f06331866b277f46249ded10306214e8604280e1013d4e660f981bea327464c36b5393a3664dc29c8c69324e7142436951f1807a47c275ec56507250e8e1aa80bb06ad0c6623786170bda4e4c32981fd275a0fa422483d3009a113c1d193910ba6022413f93a10b520c649398ebd0852108c06a9113277a4e92939c6fd06a93af6282861708de17b41f48449089e4e4c32981fd07a60e8c2e993a10b520c6413f82010b263af41aa83370e160bcc61c8c3b0d121b4c430885b101644ac35f866706222f4a18cc04d07d24e4418c830527321a8437e927306e54e8630b846f07d2113c2f683a30ba6022422493930ca60f4c0269391075616849d080d503224ef61069142a777135c7cf53b98b5e46229d4c6ab18394e763338310a727185c23783e9089e11241d185ed0c9207e406c93950ba608349ce916b0dfa162c9c95335828e0b64186528b810202b21d1c3e908de185c2a8854f074607f42d483d308910e8e33c85510aaa19cc23785ed07d24e4430b865307463d5402380d904f202dc0c08449274a4ea499a43a387d24a2c1d1844ea76f051c17743a38cf215441f480d904f20e8c05e91130106109a75ec46f07d2185c75e8448a76b126408253b381b209e442f53b180ee01e4185539780e24e5a9d4c5ed08de185c37e830527524e4c32953a9a22601340fe83d30b521a849d94ebd809a15cc2f6846f0c2e3af432981fd07a616a49d486fd060a1a849d8911327670dcc1688570a7634eb49d7c48909994eb60a0830aa75717943499178a75311bc30b85ed1d7a194c2b983d303fa4e642d453a7a74e2f1434d8d0aa74f1a343478baaa74b49c426653a38d5a46c48ce882ca7330fa4227854f009a4e44182830b0d4201bc0a0814727320ea49d1867d0d0613329d1d3a30cf6174c044827f06aa086407d802ca747174c13f927306a94e6618286a122260ecc2138571004a06e48a14ebd83f23af49cbc06f06153af632485730bda11bc30b8ebd272707e41f486fd089e09e49ca83a32226109c11680830ba602f49c980770615444e1e69112874707e402683e927220ea41d1807b0282133433a86830cfe4e5c9cc93a1871e109a75ec1f908de17b41f48617089e09e49ca8ebd231a0d5275ec5731d794e7e405886e9d7b19e43398ebca73b174c137835522b60aba9cdc19703514e662e9844f045a4e529cbc04d0a9e15ac2e98685033a113c0449270a72b09e406c82ae9d7b4cd413c8ebca72300f401b8426a66b07e402683e906aa0d6c9c893930ba6463418c8317055e0dcc0339334a727154c33f83b3089e0604266539183f201cc03b82af06064e3e1078325057e0c829c6c6f92717443c2a052eb857e0c84975831ca6b3083c9c29358a713052493c5387841e0c7a9c2c67706414e0e8c091b8a70302440b0512f87c644ba9bfd1810da54df626b810126f7121c250537981ba02929bbc13f02554dd608193738e8e1d429b8c61d0ba54dbe30786faa6db04041674ca588ae32929b5c6890da54da626b853ea6cf177c2af53658e721d2a9b1c06f05694d8610a8322a6bf0404252535d8d4e1bda9adc7fd0a7d347e6828ceb09c2347a682c4dd09ae34129acc5f906521baa9abc5e323714d5619f91c2a6a7317c22b8c50a6a31a7c9a7c5f90dd54d3630e86b7075a16224f6c10113d91a660d386990ab90d261a49348a697199c37d53498c1e1be29a3c69f0dd54d162d986d6a687082c126534184160a2a99fc20b0ba54cf6311834d0e11157e1be855ea67706e41774b979712115c5cb5339a366174a94bc6a1252d4cde36b91810ded1f763ee886ca66b49cc19053338d6e1a1296ec61d25b94cc63ee87e8a65f06e4173532d827a0492995c1b90ad544be308912ea653184441253278b26162a992c6950da5099e054861104cd46ae24391aaa6471a2494053218ba2093298fc14302554c6e06e8426a61307bc0e84a3194624c2461285230a4e4aa2984cc0b24cf3094984926726362fa4283818f1fa64c763718fa2a6374c246128c0b187e13841f6851b09f6122498cc4ef262f063c7e6531582960c2a989c72110a54c460378482a61f1ad438452d78a624b5a986c3f309fd090e12185d2a61704fc09253098e2a499a983c52922454c163a38726a60706e42fa8570a60301bc27b52ff864e1bba97ec80b0f3d4bee243849ea5f31abc26b92f78dee4bd6887853e86270d1c18952f3857e1a12978c69309ae4bbe36992ed90ba14fa975c21506b54886910846aa5d3177434886d6a5cf022406252e583ee) (ReplayFast.packedGroup 6 0xcf49e1543b867a08149df5439872e466429588710faa10eaa1bd24906bd50d63e78838a86708141884961840a2582a18c1fd061550be1fb838ca85b19f4174540da81a21c2a15c5d72372141428b8519163a50a61f684fea84f175c8dc4809901220c2a12c59b0ab5508e404884aa84343ac8c4541b8f0e20eaa0bc51123715036410862ca817443c37953a589121a12995c5f526551b6628486d8823f009c010811f274950168b388c2a7cb0b2c0d4537187660ebc8ae9370a5cb04a489dc0f901ee1a127edc08301aa450c04f93c7017a3dde1f486252821003e0078007086602b459dc3990e871f1c3a14a8f893610b60758106884b10b42e1842493fb108420885d2918705140864309828207bc184477f8aea07141cf87c70efd1e3e01780d10e391db60a580d723e11cee350857088a31f1c3ac444b88961142233c61b0e110dc6394878f05450a7e1a0833917b506ae1b881ab1fb107fe9f2876883570dc48db92d30c4e06ac23381ff1f92451c29c8fd1280a16aa0ffd1b703560dc46b38467053a4b4c31381ff0c4650642778fd1053e01c403780db227616ac0958e45282e3f6a14fc48109060fa4a08941283ff46dc0d5829b08ce0dc4969862713fa1884885867103fe13d403a85ab1fb62c3c2cc8b0a83ff0a6c4fe8627053e0a8439d848307d20fec6b3829d1fa214d47eb8419082e104c6f185d31f6e00bc1e281ff03a2230c7bb812f00861c9c39a876c83ff189c0ff92e50b4907fe7db8fd1053a0a6c1488fdb151e15a410681d303fe3e6418281f504a23dc416c85591d22126c59d41ff85220bcc0ff822f1f4d230e7e885ab06163f6c7cc86bb1186230403d473b80e201bc06d80e1227616ac27a8e451bc63f6c7e8807d005e1cea4fec627076a120403784f513fa2c12575caeb0a4e502a89dc07100de0c2c7cc446783560dc4233913aa8172bac28f8a08a2773f248a3853907be3f42233c3b900f201dc0d582a1053e0dc41ed83cf07aa119c1858f991fa23f047db89fd027601141b48035227527f67e884ad1f81119e0d5829d053646dc313842f0a3e149c23d8b050c46506438089fd0cf245420d5c371236e189c0d5851f0a4e119ca0694191451119e0d5842f236e4b4c31383b508ce120407380db204610e472744678356117c1b88fc883570dc431381ab07f61194a058467281b01cc03c82b51f0d502e0d5846506e246dca0c940d00ee01e4185812b1f920f6c1ee8f872832502c7e88e451fb63e64a0bceeb0d7605cc2588a6aa81b06ac23283fb06e2189c233cf871f92039c24141ab86e246dc3138467035529a620c848288cf3e1c06f84671f9214e47e88a69056a01e4a02c07509e929a66b392d30c465064a0587071c8a09cc1378f7714d213d40a185a71dd608fc0b985d32803288c1f48a2494d301dc1ef83d102563f6c7e08eeb0aea05cc25a8a6888cf037c6b392d308ce3914a00862328321c1c139826f1eee4fac241807707ba0f3c1ed812b1fb63f047e88eeb0aea12b40b98a68a803037c15882b527ee08b403c862127d6120a233d40b05624fdc11f822d281906ae1b891b725a6189c0d580c708ce3e1c6f18fc901923914a0582b527ee01e403a81fb03da07e422084f51fb63ddc7cc8fc128463f420d5c371236e189ca0281ab1bc63914a0b8f992802506a9b1c07526c5506e03e80ad0e7e1cf43a987790e6a025c10f82b10b4e094c311941902561c1c775827302663ddc0ed800d822e00340e1541780fa07e4a0080ad0e7a1cd404b821f0b4e0c2a0d5c3710356378aa06c43f0c42174a0d5c0d90c4e502c15a81ed03e607ec0ea82b1043e0dc47ed8f711eee06ac39b876d812e01fc79541ab8eda1de40cb81aaa817188c13c8706a80b0dc47c34aeb9652148c50243b7829606521b8d41b280a0edc57591b725a6189c1b8807300e2031c07180dd01ae16aca06941705360a7c31490c11c2a399c017807d0e764c54829473b807e0f2c35d813b16921c74291851f0e750dc6a0283b715d646dc969940b06e250840ca5423895a1aec2ba8d18a843189c03a814b0b560ad4a0b940d0c520a6c86090af20a612b435d8b4886e34b4c1da83b30c4200941b88707089e05fc05e5405a36e507a1dbcaeb236e189c1db814d281e01cc03c83df03265014a0c82b5206d0ede1db8aeb236e506c86490d508ca189c9fe940d05362c9426e8b1ea83750640c743b795d646dc1db82530536507ca06862727f90ede8db84ef15d646dc1f6818f2836140ca0c92d30cf6123c38283b702fe05f4a10942321823c248578e67096210e4594542388be14e45948f0f2169508686490d521723c5422f84b31651506e31083e92835507e0a6940f283b01cc0ca541b889e05fc38354198c460d443834a8f95162a4454784dd0b32435aa0bd0cb0a72435aa0ac51f21a9503681b90310a7240aa575d1b725a65034310910b0e0e19ec5758351031d504ea0984e109ba2b3aa09cad309ae2b72a08c5fb267d2bae3138aeb053640e407286272822120c1f48502a823039403b83cf07b6064c85a90d502fa2c14787c4b51e1d40e658284dd09ae2cfa575c0e52072503c9fe818f032a40dc818817d00ea052c77885ab15d612c460d503980ee01e41ee83cf07b60c2c0e882b52072408c8188aeb1fea40dc2ba84ad1a31503e0a684f4a81b))) (q (q (ReplayFast.packedGroup 6 0x350e6a182cb1ad935262fc83ff0b9e09346a48d591a9f051406e81949a9317e42e783ff049234f433986810a9e155417581bf00e201d46a3c1951ab1351620c809e9a7b17e42e783ff1a7a356269fc305276e0c2a084c7270e8e042269ec14b032a038c06e824c9a03036413c82b499ff006c031809e99e707e41854ce981060302673c7550231332e038806f0619327603b807906192efe09f8bb982fa062a4f2c14524f11e8e3b187a293bb33fc2ca8d00929b046491e84e8926f16642cd89dc91c303242bf4859886248821ffc32b0b9a153c2a885f910b223844a687bb1aca24dc2d483df07ba0f646af8d5d1ab6359c3718d6108460ffc24b8c9a926f0cac03a92790bf20cac6a4885911c225343dd8d651c8e353c0f88d51032e010c0fd8d531aaa078401985510a9e16944f2821f1a7a24dc09b93e50ed21dac1ae8d710eea191c38581c31aba2efc14c93a3077a1c9a3ddc54f0aa215546c087bb032a01dc03a8145037e16a46a38b66929b238442c8d490656153c2aa85530bf2164c5dc8d551b021eec84781951996361c03b8075028a1b8c0df8d3f1b120e3c24c894d19e52ee62a7855113ca165c17c8bb693cb0be45dc48e18bf20cac47089e48f2344ac3c84ba38042027a42cc85913cb47ec3718d6690b317e419589e510b235242a785510aaa154c470908f032a01dc03a813f028a06fc2d48ccb0dc60e3c64e8ba309ba13846748b9f19ce165c6a34ba3974636ba64ec6790cfe13325d1c54f1b4635bc6c38d451b5a1564165849d174527966a4832b0a9e15442aa85f913ca23846c087bb211e065403b8075028a06fc2d48c9d0dc6332a64ec5cd0a9e154c1c784231b1a360c6d18d6f1b4a35146d683ff0ab2127464e4d838d76362429d8d829b1b36d46d3853b1b5d332e6db8db30d7636324f2cd670dc6332a4efc9e50b2e277a725c0b5089d332e6b08ccb1ab9391e2a7855503ee06fa6c5c5df06fa4a126b9c2ad0ca92166033807101c2039c42c4d7180e201d40ca8d669a9347ec371832b0a9e15542fc8d6711c236043dd8d8d032a01d40a281bf1a9235cc1658b6e9a8f35c46a382cb1b1536060338069032935a64f089e90b2a279a69dc14724f1332e29b8d6294d30f540708415090525366b485591b012386470814b00ce06524a3c0e114d1250e070847c927b14ac52845318a62332a49bcd551a9e0b2c69e493585520d52470c7bb076d21e6154865090ef173433f85028f7701c407180dd10b1170603881948b0f0f7ca3945618e1647921d3c0e709010c2634e86ee85cb1804353918883431a8499540038082000c71640518b821714145400582864f72001c1a1008a398c2c384c11cd60e9c1728e210006397c1b5892f0d42158443c8e7280070b9471083a7008a398c2c384c11cd639c425481a10086392c24d88770006234400288e10aae0bc472382cb0612394a002c0490a723914733813f01ca01ec8ab81eb1ca60b2c7234003893612a40028003009e0144164869f020e24dc3a5874d0f761fcc1bf84e907f6143428e8e6e85cb0e9c0228e630b0e130473581a10086392c89a82e505be1a847238e53125e397c49a8e7303e247aa49ac6bb0ab22532497c36b071d0e9e0228e630b0e13047358e71095206840218e4b074e0f4c1e783cd227e39cc7338e5f1c8e14e42ac88e10936388489a86a112852386002804f00a213a41c187bb0fe1161e0218e4b008a398c8a68e730b0e39ac470807700f20f340948e5f01e2388424d89350d760c2c72948e18b0e39ac0228e630086392c8a68e7311c204a40a08e530d7624d449e84d7128d23860d0802901e2388443c86a1071e397c24d8935125e1aec2ac8e5305ba391a43cc1a10086392c1848e530d7624d4470849b0596397c7238567071d161e0228e630286131e1e884f28343010c72580451cc634ec0d0814309820f4409480292276161c1d941cf87e6113a0d0ce45027e39ac0218e4b008a398c0248d3b0342160c2c38e73227604a409283a702fa397426393151ca60d7435d8e4f10f248aa0d0c0431c9601147318d3b034200a401380f7039e131403c83b2834304fc0218e4b008a398c69d8129024a13140be81a11cba073c263c1ed03de393c1ae8e52898b13142638684a91303c409e8128a90f066c0dd548581be450a7f9c25f1fe5163e0f681fb0b1d4ade2c892b70b11520e2b881f70ad12c6e232845f163550963459424a637039498d44798bda11e406e8428a8171384353940b0a7d5206322863b0ba551fe0248047031151ee8ef947aa8fb4494190547b864644962e89124a8f3038c847547787d211bc96e54758e16510aa39c14309ed51c63a0875e8cb317ac19393468caf19642e08656908f1524423546f827e049aa36c6d728d74a9c35e5469804e072a956c6030a9216649565467831e3f1aa32c4d509994b0e9619188a8c70eb435b84c8a8c343dc2e88322a8bf4b0c379545d8b361af2a2dd181239151662fb94578a361bba8acc55122b151561f690f6a8a71c2c375545183e60aba3c6c7350f19513ea1186bca5571af49558576a89b0b0c8b382eea8970cdc3845449a31216e418844958f26202c42082cf092a1b02a23c80b1065511614e8224859b0be4166519f8bb6467aa21c61523c1510635d849e901f101c3e7880ea87f0f641c9543d8c02) (ReplayFast.packedGroup 6 0x10a2a93c825105d54961e985acaa4717bc32a542d8ce250b296fc20d25bd54865e5833d1821459610a9164aa3f0a6ca06551d81e2049aa4dc59b2935546e2ee86910ab9468e34182c32345546635386890f561ea438f90eb277245e2a4dc6052935545e27e84ff09220fe4016518d87da4632a8ac03b00d600e4034830b05cd544e0d781a2a81b18042ea82e50b3650323c8c1a728661e4416655118526080c93554fb90b616e4a7d550f841617bc2e948018bde0fcc40051118c1e0a6c88886f89577177c2f08abaaa1b008c106824e8f0f1e1c43354b9a7e2482c41b5433857650ca67ec59b19f94e4e2a89392904f1b2441351eb877647aa9eec13327b91dfe1e0877ea5e3142497852f98a424be21b9c04d06e54bee34992faa937175ca5c5439819a526a299c0810a65003e066800e823f01a408f532d81e24cb29e5c60d28714f061ea93ca8b6b16d49e054e7826a539aa72c3bf29c948a602492289b1b04dc6c64e5f819a397a6c4c0cf1b11368e09a8da2a9630fdca5842df828e0b7a3b6c1fd0ed92a3e09a8a8ea5471aa4951549183ee5242a6fc3d329bd53760fb94dca7c307dc9f0550b829a0072a57c3ef295d39ce1ec8e72a737075c9cd54258baa5092423c609108d4d661949358906b04c441a482d8d5a20b2089c145022536de0418db69acb03646b24003807e000a497c3cd125d33a606a8ce888cf1acc23353038d424c0a95dc3cd25751cb60cd872ca2bf00ec8af55098c4a02ec14748278a92209c8d8550785365402a66c2c329990b3634782ccaa0b5044207824aaa071c2c89c5501867250dc6d754ff85524d0aa7ec7a510ce1b4aa7dd12b062153e63388560a68f0cac9a354f7a90e1622a7ac5af0b664efaa79c4190ca953c61ef84f6a9df0fb4872458d8c3e1632a76c1fb0b5935660a38d58a9430e2ca50838ea9d70f1c069871ca9d30384052549187b252426accd5905b9539e25980ef0235539625684310731538e30b82b4a9c303640608d6516b10a0e10b828316b1537e2c183b09d7b0f6475e54dd8aca06fa9dac0ed027205649da54db8bde194a00bc10d24f2008400b81b322851f5e3eb8468a9b3172c2e88452a9af03940ca54d584fe174aa69c0e5211d534606d80c09ac307ec6b054cf81ca120a798c0e11e615336160802ca7bf066c9ef54cb81b611f2a64c61707d2531e2f685d2859f0aec6d78791059d48a609f92288e07188c1a88702a98b0b0416191b2a98717b41f48f55298309c4a5fc0d910bd4bee28992faa97b0f8c20154bb89c214243608665093d46468c8862ea9730a6c31654b78c461c0433c85d2851b05140c54285851a172c14254b58c42188c30d8b2e861317c418454b390ea1be207ac145021a03d428054b1891e1402956c6b109b24ab2a57c0990422023264dcc9b1386144c4d44c9b8a32145c64d50b19cd242f421990b0a95b184c2c454ab834e3f7a3adc1550eb61d129ccc3c306d210c49cc53e382624f8aa54c7f109d9529e3ba81c6a94b17a42b554a3817e02f421782530efd4f7618093dd022d45361d7914d0765170603a85c0a94317cc2b542318462174aa4fc19703854fae9f5809ea93b0f4403d4e5f8102397aa4dc16b1cbd52661e78441075d525e3e380609e63105404f4d4581c2351204ac15700fe034491c80949bd337a40ab8f3084a3053427b4247848e17141285495829a36d2a49c2c9060952462b285a8a02f14e480b547382ae51caa47c41d013d523606e809ea91703748a1548786d60f341c547f5882a11f2299c0cd086a14dc05687f50a6502560688401012951ce03f8094a83b1ad46d953ff83fa01ea9f6c14d27cb035c0c953dd8f321d5a9edc07d019202b29ecd13b024d4f5e1e883aea76f020c06a809ea73312d41cc511b83ee4522723d11b1c8d4cae3108706a55f07f4186401d87b613d200bc017003a01ea16ed16702190b4616e82d10d094a16665908ea4570f6c072847ca3d701141b492aea29b18742c55137810a021c2e94e738aca0e32737c3d927b139ae12f80aa83d707aca434e5f886602b2050c07100f20284012838a9c8f05949454d738bde35ca6dbc0d5228536d601b80dd00f50dfe1dd836907320dfc3db87c09b6718843844daf867220da6d3c68922f1369619e82050de9111e19593ec888b0dbc1c8427d888a111c2e9427184e209f42e94da389660462206c0e1081a021c0504d8d81da0b2c0814d898446025a6c3c07500ee4f6a2b1c56305e1360e3be81c69ae31b8c3874d6f83ae065c0d64d6d8bda10aa6b2c08904e2030216fc2df0619358607391369abb0f549eb4d5b810202aa6acc2df1a75093e124824f01be027a6a4c67f220933f62cc8cfc9a8f04c407581169a7b0f6c27b47978c9216922e7c57f0f2e0c022aac03b006e093a1ffc07f01250aae69e85f90ce60ffc1558d490b9e1a046a38d5305d6155412780df211e35622aac54f0aaa4e626a9c14909ed351e1ff8d469aa301dca0e42ab87fe0aac2a78553071e351e03980771a8d1eee09e93fe855717e433983ff0dd6352415587ba9a8705140ca47bb9ab219e42e393fd031e1c4c156c3510e110aae6a48d3d0bf219cc1ff86eb0d02153c2aa864905560ab46ac8195028a0bac0df8d7f0d0219cc175854f1a861eec6b78daf1b4615645b447bb96de1aec3dd84e116c5)) (q (ReplayFast.packedGroup 6 0x1e4cb084c7b8d1a26044e782f9090e1aac576960f10950a8e1518c7b179e0afc5158d5f869e3a6263dc68d0c2a5154151898d0a2e1b4c433872310c2202c3ef83ed14561e34384833706a2304c24384d90d562bb42d884a105e62c1c15c80fd0a06448433a867f154e0bac176822f229d1e361f6929a8547515438586150c4e0fec3468163031e263428b86d310c2216c43288670fbe202c89587630e460824151878d066e0d34583912110534e3c553478d857e3a62151c4ef0d1a31c424384d921ba357c7cf849f229e0ccc1bb9303045e31ec2ac8f6c84130cec0a895cf06c20d8c17e80cf2b2e563c414820905461e3404b552988de54a2b08d58b1759583e3ce86cb05760cecae3883eac1b1684329560b86760c42ad1c86110162bb46094a1b9436568c53356098d6a46ea5bdcc712b462deaacbc33b0629123e24784912b2e174aab5c5ed08de55aa8eac61508de4752b03c46f07d2109a190c329041e55341904a8d853a0a6c54647ad840a0a741b187af0f5a1eac3c287df0f3a54e4414831102ae19b4250560590aa1c8c1b0537581d604c49ba55fbabf62a92948d2910231578e1a88db2a6770c9caf15297a676356494b5603a72e0edab00d5ef0a8957fe3fe8544abfb0a4ca8055fb93ea57c45425581a9e20f7cac0431b869a0c6aafcc61b0b114cfe2fc82ab267d54f614d953cabef41dc37190baabeb0f5c1c955f386720be4a048daeabe31ad415655ef90421ffaa99c5ff0b321aa4a9955ed8be215c2af3c29b2bcd57ae28384e10d1a56142cd9283101a199442886bcabd30be4a8355e78c0a18baaf2c03d007615c2af1c34d22c9578635a84c8a5071a341be92832b09577e17c8b66855b188c15652258d1a1f7c40586c50d82164c33292250ad155d62439574abbb066c12555db95662c4caea8beeaaff17949688293040655fc4315441a3f20df4a2055d98382492aaebc4d921ba56f6ade849e813718641ad409987d2185c2f684491eaa24bc2138099013602f2938c04d24e2131407d4b5d85f22d72aeac2030526557aae9d137014557461488652ab9f05440af55cda346572e2e68684a3470b048d155c9a99a1a12ae3c5bb0cd60c42257c4af10810c7e191831f057e0cd2ae2c3571f55570e0ab8ddeab830df4a5e55bf8c4a113aadec59306ee15a2addc21506960c7aadcc2bf2a5556de09b84a0ab6b0f8c41155b382ca39b28d2c5e30c224692ad8c6930da656be43395ad8e464482249c6bd09265092ad5c6930bae45e443387232b4956a6025804d0b21569e2e8824a8ef7070c3bd8754ab4b0a6c1b155518bfe55420e6c0790399568e17c8aec84cf0cfc13345798bfe16643548578ab43188c987559f86ba3eaa081c0ed02054dd69ba8116ab3b0cdc233559b80de2e8a8b3d167022156663be871aab2f085c109802cab2b1164a5e559387e6474aac8c2eb01fa1282ac7c339040e0c52ac6c49b1f95562e17c936cab13054478e50dd8d1a4372a99d533233d2bb63468aecab0f18941f985d2a6db0aec9b6558586fa509286ec6ab21b9560ea0d862eab0301d42d6557f8f0a089aa92c5d50b3618aaa1bd4372865093e0dc956f004a093a993c58b2a4a1642807c339201d207e302878b1042207c993919eaafb12543cf42658f162084132862d264f0704993557b840e0a6ca1b8310aaf31dc438d55138582544aabbc61b0d66162aabac4d9094141261008822892b1a3424a504787ae0e2a74fd0471d3e4122a89c20d2a250dbe1b7956eaa0b082c1b685fb0416153c98181b92a090db62a785f526060db4ab75573853a0d8aab8c03b006e091a00fd3032ade00f400f802500560fdc0c843fd87fa18baab6c73b2ada15aaab7d303034255b61ec838aaad70fa4214533b8d424cea404c37d101155a628185c30ca5453e2f6914eaacf101c111835eaacb521c2b6556399964502ab0c33f06c5557e04885e7044d557603a806f055d556e2f4873a9db73e0c78c81691db555662f38822aaaf07e415755559dca05cc71f5047a092126424e90469d3f3a7c24b8ea0aaa73e5476e81731c6d371678d8f9502d23b726dccde11b7205cc6e252e3864a4b8a8eec60323b955462cc862caa6b54d4622554fa24a553a904c5d1064106c635081b0a0130be48044e998646172c2e89208883f3a6479981571bd9103e207841f0ba54d861a69360aa9f477c190554d858e04441828e9caa9744dc04f48098baa166ca1288090c590db61b685d2aa93037c052439186da0e425adcb5b1f0154f6302862c836317cc2b481b10ad554c6a98953d0715551e1b6838a9e7b0f842e9456f8ad615bc1e6836b0be60e2a5adce8102b23c62576c6ab09b21b0254acb5b152a2bb2751cea31e7a055c6fa52b3aa8e311a825c67d0d064acc3844811902220ba5adc29d05262d6a77ad0571dea12d48255049a0aa3a8c24d9048aa8f0be45b95545849a4edc9a0554387a6520aaa0c0e7056d46f68de85d109fd27b64f68bc2952b0a6c54a553f8d061402a41d4830b5615a2a9ed53100f20f640dd856aaa77136482a55398bb6089aa9bc029294154d617c8b70aa67511c35e52ad86160bb21c4c68d255906c60d88388aa6315c4a4181baaa5f1a9c3578cecaa5b17b430b83e91eaa11246db892f084d474e31291d2aa5708541a58322aa530fa42f68f551b6e) (ReplayFast.packedGroup 6 0x31c45468c13146213643d65567831e157c19991690dc627642da83571f5d276674c915523c1273e2da95c4927b13bc28e89d9139e326c49e496d89de063c07a896c975b36943c04ad989de063c5d649a189de063c07a89a0957f1b8c70c496d957e25b4ab38ad898e317ac38586e89343313c63889a12acf136428a8fcaaa9b0be4353884c990308142f387908b6b562c2da8c80aa7713bc60995892a75551601e80391d3d51f6039806f071613dc74f520981ea1a345f18c2106fa127c61487df10c249fa8e6c2d50d09449e1ea844891471c14aa287088abf449c277855f060a577c63d903c8abf449c2af80f5057e54548e680a32412228ca3e520981ea26342778be32ace304a893d5912bbe0c142af80f524123cdc893954d131a055c0518df0ab23157c15f9209a41243da133c78b04cd562664d8cb32aff14544ec5567812213646fd455f8abe2f3aa94c489286f573487b455f954e157c19e86f1040a03d4a1b8be30bce1e442778c7b210a419c38983550c3226345fa8091074637eca81d4e9039d50de2af80f51b3336645f14f6d8b9a43da6ccc33d040a179c3c890f917e935e60488caf9b3250da3c8c60d07c64f0a2afc55f18561e445e78a8d866e1a3419d833914562a9c58395f12832304c233870b09b2308ca998c248f232f3c5538791151a0ac46128b07053a23e447d8caf1af22d9c7b68c1309de13648094f6d8d3e122435a91a30d091e4630a8790951b3db42778c1309b2419c1a88a8c9edb57c4546c18f145656244c6479181ea2f8c3859503151a478416484ef1eda1e42a1bd5d31bf52a3630a870b15192d1617c94368abf54642af8337168a30aca8ed30f2a8a3a625a2c4ef01ea30a460985132a51157ea8c855f160e30a428995b1154d157ea8c8c2b179e188cabf83510abe30a4346851324fe216c5b38aa7225650ca2afd57f2a3a2d1437e8c290d1a144c93f95a30abe218460982f30cea121434187df09b25642a8ec6b50912157c6145465822a51922afc68d0a26178c93f886310c2216c4338aa7101a1f348958723040a0c4415c850307c2173434286a118420df4a8e95670abd55fe98784ef18f6419aaa2c6150e2954a626c851d20fd5476179837d0d1a1ef43ef855f23f2069435d82e701fa129a09ec13d2a39546607a8be2a9ef0d0453354578d4e2afc5c38b2105f2213293ecc29160e2634048957ea3df184ca2b46ed8dda47bc37750498f9a20342a385df209249f2546d1390bd62a34375906f0d3e0df45db54578b4253dc2b4543f81760a12407c5df06fa17ac30c82a9267e082c1f093ef049a0694047880f0abd32be17c95fc95c72e1c65795e916412a36a1f839307aa193a49ec4d921a120a65468ae305262d42298c0dd076d123e10585ef0552551207ac0f50547146ca1440f587da03d418295df05461c3c18a90f718250c5625484d9041313bc82c40f581ea082407a82bf2c220c541a18341145654ac583431581ea20a4b0886a70d1a0c54614853118490c564c683ed2c221a9c07a868d0bda30a428b85e527ea1b3c3078c23160e15448ed42098bee1a7c193945681eb2f3cb08833d07da0a8c47c88fb131a082461485f70a362dec2238713154e081487284ef1826136407a83150f4a21d48cc952917e903d607a83550c32123a104c33d0d4e0fec34695970a2e546442d886521d644ac3b1918905ca0824307860d184a28ac583893d17e919be364866eac230a8c61551fb81763d52533c60f2311123e8fd848f0a0124f623791d281eb424c0ac8fa901ea3ad2298c60127e914be298852f127914c62988a66ac1f18042eb92c2892f166ca1284970d79573e17c8360ab57508442d55978a2e1b4a51ec61922a116d6ac583431479125619e86a70d920be415d85b5092a16ee3cf85ba8cdf16d433788410f4a16ee43794488b6b16ec2da54fda9fa20daac5c33d067629d2a87c60f06824dfc8c451db8c32476aa5bd08520de126c75853f58bca4b0a04bc07d0192025a94dc6192a1d460e1eb84f689171334265848b076135560f682ae8713530c93042a385460fb41c49455169e35528adcc131edb1b2caef83050d1a121c26c86ab15da3614425883f05762d9a6aac4ef2bbe0c1438a905918f71364609438985460e24a2a8c7b0e2a2d145e782bf1abd2d16277818f168a304a63dc3890a3617dc34f86ef064e2f3a5d6cc71168b13647e8438987da2eb463d8b7b1aaa43dc1c483371eda30a21c4c707168a18841c44f6dab562c1a5a2c4ef212e13645a24e998d6a1c126aac3ed0c4647846aa85fb041652da6aac4ef061e0ccc60984d92109344e03993f4968b344cad58b449a1f188c8a84c7b87da0a8c38a8b4f8a3613fa1c4c339168a2cac1c48467169d2eb61518c2496f71a7c93a4a1b88ee0e3a3c8cbad1a1e1e4456c415182a23caa151c61505461e3438049d3a11239640b98efe813311bc04c42a38e1630a430a868d07da0a8c63d94551aaa274c28b86d310c2202c50d8b7b23760d3c33e8e989aab1a344c685170da621843c9880b2b162eb4aef8aec98f70a8c1f6870b0bda18543468163031e515463d89d30a2e1b4c430880b16f60c14aef8f891aaa456c19a49d39302273c4d082f915da212c38f910124ba25b48c189d298f713bc0b1818f0d1a0c3c1988c7b0a2e1b4c7cf886109b2)))) (q (q (q (ReplayFast.packedGroup 6 0x138434687df101655e2ac5c3770b264a3aac4c7c90e3555ee397884b0fb655e6ade9232aaeb53e437553cd81d64f32ab3c207062147762ec91dcaa4b180c22f9524875b1adc1d6556587e6456a1c6c36b071921e62f7861910f1556622a8652aa771474986552d88be18baa8cc4650bb218ba515c60d1455536e2a8861f22a132e622f8cb8a8fb1494891545d8c265832381c84b10921c7c8758702a8af115429e53398c2e4ce24a6c1351299512601995791add502e2f195b4a7c306bca8653bf8d1651729dcc80b0b75323622f846519194d1e283850b13554d162328b80a66714948e453298c1a1494a05530586aa061a962c5f9268d33d607a8cf4a57f137429e4287841618641548286a5330f7490d80b308f9041e982810683ff065c0ff81aca52f138407a50fd8a4a43f2946c30f06590eb61d684d2a507149422f853ca4ff13f427f8675251948263079208a4fb082c144525f8b8617243285223a76e0a2211cc6b70c3e162a114c2290472174a904c60d1669282e502934d141547be8d18bf492db1a344b651bda9ea4b0a8adc625267d2fd62a88bf4a22b146c88a86e89cb7184c35b85a10b11125e34684969cab0c4490586d69b5b184c1674d99824213da6bfc68d2ae931ee0fc916098574f7cab24c2387c2140a5fac4892665124e24982e497c717ac34e91ee977b44ec0964b958912140c5ca916897770484a784bb78f3a1c7c9a28310972b0fb428e4b87828204a257cc3dd08f923e610388f895cf44fc1434ae3840a4eac9058310951b0fb428d90e494570f8caac49d98d1a4a624e7d1df28c126862cc857693031a9c8f3497988de54b24b6c4872bad247e355891e92430d143078207277d247e346848709b21cbc91144938b36151c35386c90d1a21c4437880d1016124c42048fb9eaa147247cc61107c620922b4c5e90ad11cc62f7824a8e074ee436b46e1a1d644aca244685a69a4b14a31455f8b2e1a62190c861059f1aac26c84870fd6202c25b92bf21b9093eaf2807a8493035c05f4151939e2e1a07ac24f0492054407a95df059e2634080832081eb1b8412795df060a03d428e953a84932f3c12484ef049e456a124c249179d1456289927e86db1ad438189d884930924167849518550b3e1278b6684931ad41b68561049223ec378824f2bbe1224346855f0a2a04041678b0686db092447d824f0d1a54641b68c290bc652e4583436d977a144c1b64249849e577c18295f125120924546818f1f1109260a892892be21ad412795df060a03d438a8331055217bc10586231afe09341249587278e0a2489f819b05e247bc9f095f929b60f3c4a1455f81ea093c571815105562be45dd86052af60a6c15c88090d0a1a745db4515930225b4af4897886db1b2c57c8bbd040e49fc2f1885b2256571c87b90f907c24ca45ca424f82a24e3c5e7824f179e248434f8151065617e4375870b0abe111c28280f50a2a0ce45f18c13184a2c1c24384d90c46082c941836d18411456365855f0a2a248434f8151065617e4375870b09de111c28282ab01ea1a345f18c13184a121c26c86ab0bb24a0c6cb906718421bf41a881a1252e2c1c2c982b92a7a208439845158abe063c277815112420cac28a8c128abf2f3c47c824f92421a7c0a8832b0bf21bac38980f50d1a247c34f832b0bf21bac223850517c6093c610837d101e0d542af9062849f30ac98181a12ade06e412794870b2618d432386490b420fdc1058449048e2fd46118355276e396c9d184391ca923ee19b83392b422c1a47cc48902a22484155869f0d6a1a1447c88fb2345248637080f52b1214740a894b12ade304c24384d924111b8607a86e0923f0cf4615455f87221114281451589b23e7a18ac5d107ee0fe42aa802c82a32a9c28a891f02a2577c18283148a2b26340a895df060a157c19a80f50dc6546404885151bea0294051806f004a49e4a3e491f9342263451581512bbe0c142af832d01ea2b6487b83f9014637dc048891f124232d4a2b91df2a552b660c78f98934312240a895df060a157c19a80f50dc626345f180910a2a26846fa4a2b8abe054419a83052bbe2b645158315862a304a515c55f02a20cb419a86e31456054418295df131a157c19a86e3031e546428a8f9295b346dc546c6e322d1273e5dd84591729268605180870a0125b64ed947513a924f6a7495490ca905462af80f502a20c9c28e896d0de21c3c4d084ef127a304c26c90d119361454659496d81ea157c0a883270a3a0afc4d089cf15ce25b4515c34f2379273e07a868d18562f8c9b0927c934303d42af8151064e1b8628e916882a3157c199869f1342054437086e70dc626345e78aa7067a13bc07a820517c631ec2f38091139e1e4470c80a52a92309492f8bf48dc32f3c553833d01ea08145f185e70f224c345fa415182a2157c19986e10dc62a9c4c684ef01ea30ac5f18c132832024426c8b071c320a4caa490308dc3157c19980f517c626345e78c13154e13bc28a84d921a202442af86e109de03d46158c13151a13646d690931c2e1bfcae949a18abe0ccc8b486e3179e03d44d08d99154d273e1028601053a36943c0955e934346dc61547ad8d6a1a120a8c55f0666559c0a886e30f5905460c78ad9131a054451547adaace54640c7855f066626844c68515139e546428a896d0d1a) (ReplayFast.packedGroup 6 0x1c8c432872110b61d9c07f8615164a02a40bc86730ce246ec8c689ff289644820bcc50926d24d549c7945515b902a633a86712376291c2939369067e02a429f8ca728ca05e2592d595092e142497488650e4203fc30a867119fa2c948dd834d148e4c3c9b48ca699fb19d49364cf781fe185424b95950bba19cc3388cf718d646ec53185272ac21a4467e8457167e327c10a914e99fb149c2ee93550d222b4c22b918d193d2cce9aa8b32813302644bc4ae987e6147494d897893d33f4c7d1851d147a0cca4aac6712679116e243845a92a73d54993445b89ae127a171c6c90c1a0f8c41187a110e24d2c18840ff981a03fc33a81e3a20a2ff207fd66319fa14942958d1121ee0fb45f583ed0d420e441f085c319fa183424b95950bba1bc436485470d3e0b24289837d0a2a465c431895312aa20343e6940b23f24d9ca5e840713d2078c1e4819908b6024457481a920921dac17187270e1a03fc75f5663ab2a125c61f85d52cc61b64974851713ad598e67e8c3f0c02216c87586f30d5e306c67e8c3f0c02216c87586f9066e33f433b9461067a2f5aae8c3471465465e2ea851306fa465c28a55958d3e3112ab4c6010df1558628889caa23b117c36c885d22394dfe38a8700a34b14648d25197a32e5652993c51d220d4b7628991f924821b5a67eccfd188d4a0e38f925c99fb1a7c38a8c3f0356309a5abc3ab256d125e3508497186123ee30c914e892f1a846038cfd0d42125c07a850909c223ec2eb86d910b6219487587212c8a4a0cb308c1491f723ec96e8b5691f7125c67e80f511f64b6296eccfd092e03d430786a72cca0d0424b46858d0e19d43425259a33214ac167886e892f125c07a4d318bae1b6224bc6870d4233f424b8ab709c2142436988650e4228b45fb85270a7d2cb69a6864725b92ade33a9104892f125c5968467066e19d41a88ab7220a33f428486870d421b4c4308497165a186c3388d3117ee305428f82ce956f2adc3508bd09a631b1c5fb8b090da6081c308886310b644acae3940b28aa2f925ddd34d28c62eec1d64ab7965a125c34f92d30e2a19c499e84e119fa142435092592cc64d5458441b3a7be06cc993449781ea125c55b8b2d8d4230d255bc6a119fa2cb424b8ab70c160d04354966519f92ade28486871a621a9ca8744a7806200d42534497892e03d42708cfd0a121a7c38a8615165a19d455b8339040e4e44430885b10ca219c405912b0e421c8c18886672466164c2a2836308aa0a44ab44ab7892e03d42708cfd0a121a7c38a8615165a1a8434395d1067e470cb318bd3156e1aa42f784e10a121b4c430886510ce202c3908723246615149bf9560acc733f435086870ce61b4c43287210a7e149c5fb88011551574624b869f0e2a1a8492c8bd0a6ff164c22a95d0a4b318543508671237628b23a2d2590e89125e59686710d4233f4616860b0d0e4794617829b0bae16648c98513092d49ce2f691da965b2cb407a4b578d422c22596ccfd0d4219d4939937f16ae4b64292910516594dfe939937f2cc5599e19e9665a31246049c8537f8d0e33f428484e12cbe1aa43508c350c0e23ec9bf86f291f7149429485210d421a7c5168c2f17ee305488480bb11f5598e3508c2ca4e733f4350869f0ce249cc43287211612138428488a306a228b49b4853f182a149cb30d0f917ed49ce343927319f9597e35485d70b3251b267ec69f0d4230ca4eeccfd13b9125e28285990d5217fc31688330f7a202c24b90dd17ca53bc60a52b988ae0f8c95c565d8d4e125a97bc34325ed596e27790d4a5b3142434984e10d4e4b62b2cc62108914da62919368a247149c8915657831e149c7e951dd85364772b2ac52325e1472e8e594ce8d231a4436b885d0a81594e1a190ed26b9594607182b6a6cb4d949f153ff87ba4ffab27c72b0e7e58e2b26c2f90d1e1afab25c3f32261592626e90f0ac8f0a748ee524788ae147c92356458a42590e35791e6a2230d0488856418d4e1bcab1fc2132b0d58f687594f6ac7758ec5e4426d83da067c13681caac774d345e6400d8ea61de4006563980fa02aaa71c23503d552fe06c94bf29c6030ab1bc3fb290d58d68188e9b0936407ab19c2c70645041e09c80ed020d58c62f6870f0ca158be1f4846f084558b6037810eac5714e481d52118bda54ac340921123b547a6237861723d158a6a8d924125d1589e371905ea447186410582a924460932b12c8210f41163695d858c83ff075c0ff455f8bc2157ab11c34f28f558863499596aa3f0d04a8f5439810250e2299c16d0a65003e1de800e823f019408f545d8bd251729b3c69726cd14563498514ac0f17b4b0351f98d2e47e234cc5e10d311db6023876ca9470774a51561f8bbe5732b0ecfd31d1e05746f055058c320aa4a82561b87b611f24b0c20712c157e635995f8a22b0fb42fb9114ac3336dc8899606ac2f11bc224561583ee0b9ab09c45508511c1638091550e0915be9ef856eaaf74f7c2c5483f89c21a3441f957a8977011402084baab6356c497455e58be25792b08c59b2b7957361be95ccac1b1c9418855fd80de11f2a11c59713b2508c91955b18b2e56c2980c0732601575e05183f921ed44c605d9130ab9b115ca5e55c58a0e32faa23c5d50b364efca2395bd8c06117c31555b58bfe18aaad8d2a72465568e2f8869d2b23)) (q (ReplayFast.packedGroup 6 0x78c5f080a90c36125c33892e910c20b3c511852301e9078e34f8b9481ff02a407f84e303c614a407a41e3869216dc0f143498d0e125c05484e30e0616dc07f86a70de21a7c33a867315ca2ba4974886110b6202c87594f7164a03d438785212b6248cc2c98349165e294c53c862507112c9605484970cea138c2db8ae515d24ba4431880d164a27645308a2f165f16dc33a8a29075a2892592c5b714452ba62828513280213ea572c4e301fe2b9405445b78152138c07f85b715cb149407a45b78b6e19d48828abb8a060fb45ee45b795ca02a427186a7092e1a1c2ef8abb0a261454431886110b6219c40687cd0fbe43ac39189d923f253dc2c98b25231216e42db8b2f15d23954336944106c12cbe24b85df09c619dc33a952b12ee44149c791f5150d2c96271849701522aec28a8863101a47e42c986a710b643aca7b89d915ca19dc19b833d156e2ba4a95946116512ba6b1d8bd290130df435386010b3650944048807101a43ac428918906ba1afa55dc675220a2aea572c0a909c603fc29080f4908b21148d84ad5a2ea474a1d6d34d28c6161c1d64a6189b229361be851525824bea507c59725551c0e2ee859b24ba1b3e30086a710c6218442d8821101643ac31686bf06ba0b92342d2410a29138e60280a901fe1a9c24b86870cea14943cd85dd0d0a44142714685892e1e6c2ee80ff0a42149429480a90d4e1a1c56a8a0f149a297488485050e061b3c3428a6095ab1e6c07f85250cee54ac55b8c59067a125c2ee80a90d4e1a1c961860d17e129c630b8448941f0d0c51344e3964e183c1a092c281ff125c05480ff09c629c45e580a901fe4b6407a49538bba20b636c80f481ff1e6c05480ff0d4e125c34f86730ce22b54588882d1876187c94b8953188217b45728c1d141e49644378bff0dee0fa48ed922e95cb515407f482d8f3602a435384970d3e1a1c33a86710b2e47f4438886f102e202c572882c95ab1e6c05486a7092e1a7c34386750ce253dc1a0886f10162b5461d859727462b9635e90dd072a13542648c1c95ab02a435394f710de202c34f84972a3e31043cd80ff0de21a1c33986710c264a5c35e8593249658c4136914e95771a7c5ff4a0f987636b460e4845a3fe276207fcae501fe02a435386c9092e1a7c33b86750ce22ba4a95938f220a482437988711576283c5f686a724121bcc438880d0a8e47e4ac289d90b262c443648845040607045158cdd2496338255dc54719422d0455d8ad5225e331a574cae915ca1a7c607869f01521a9c19e86f710e61c8457280f5252e26bc29f4ae98d3e2f64572c49724ba29c424b80a909c61a9c34f867510b643ac3799327159718345e44a71815203fc35386770cea19c4a95910514e2218442d90eb23fa1bcc37b94f70bfa183419b8b2f164e51841678b2894e3125c33a8a7125d1138e35384e294e3141427e49af8a16141c4d74a578d3e3072523c69f17d9283e9c78ab094170d0c4ae498187521122271d25d10b643ac19e86f681ff02a407f80f509c5249e6d68c3a89c71a7c60784e31302289a271c5050152125c2ee86a70d0e19d4271945f220e183452644e3892e138c96780a881ff02a4353849701fe249c1a184e30ded249e493879a930302a435384970d0e17741a19336924f03fc05486a709c2249c97b49538d4e26049cf93be924f142c284869f132d1e6e34f8c0e8693282c50441e38d3e28d207fc69f146a02a496c8a268153125caca8c2703c6265428892e910b643ac89580a9069229c461389952b2a078c05483130d0e125c2ee879b0692283c07f86a10d3e19cc292852114ae29ac5749108869302a407f869f0cea0d245238953124d291e0f19595184e125c4ca851125d2216c875919917f90d2660d83492b2a125c2ee8c27132a14449748c0d17fa515452343498d0e02a4aca84970bba078c34f879b01fe19d44a98b0e8153309c0f180a90a42149434f8675172a441466740a981522f5c51986772a56565461381e3092e265428892e910b643ac4ff8b0e81532f5caca8c2703c62654288849725d2216c875834902c602a407f869f0ce62c3c30c82150e1e063c7eb914f0a3929c6ae88406948f218c3e695cd17d5254e05d8952924f565424b8c2703c6497442d90eb0cea249a4ffc3412691275e2948348924f2c3c30783450df246c4292852118722ff45dd8c1a9247460437c47678bba1b622e7c4d726f5138e941886c880f1be437b85b92739099e148828a83c7311c054cc27181a02a40f19595092e03fc164868704ce0cec92e88670e460d841b181e505221424432872110c61f3430a90f928aa43dc2038923124e324c293854125de117423084e30b9d101e1f085c30bba0df496e84030b265562133c1e32b2a125c92e88650e4214249b48c1a83c719c40f182ad1465078e33a81e3092e56540548675161e497443185dd0d8e151c0bcc611040e308c41140a9815205e41338ab718c1099e33880ff0c2a46ecaca86770cea4e3c9b0850307e6331452b8acb0a122cca0bcc675220a335a054c4972b2a177407f868719ee02a463f81791962144c1be83e30dae218c3e68407271e2b9404889d682f319c430a91bb14e21a1c33985ed13ae0fb48a7918d23b6145c1008ae516a61b5c149826710c502a667b8bd7092e56542ee850925d2218c3e695cd10ce) (ReplayFast.packedGroup 6 0x28920d4c0a909ce03fc07a86710ce61a7c35083e70132078c26c84970d22148c2ce81e30152139c07f80f50d3e125c33886730d420f9c04c869119ba165c0d489bc8b6f18444de4099a2161c5404c8d0f12f1156e05484e703c6125c2ad80f509b2147c2ce455b8152139c0f184d907ce125c34f86870ce216dc2ad80f50a3e1e6c53d8dad0ffa0f9c34f80a909ce03d40f1895f0a164b323cdc1e30152139c07a851f0d0e125c26c85b70d3e19c449387fd0152139c07a81e30d3e18444cb455b8152139c07a8687092e02a427381e309b210bc35583e701fe1a7c338851f288e29f42ad861b059e1ff44f586118a164da22adcd330b6e33821f3c0ff0ab618841f380a903c6139c24b869f0cea136425480f509de1c54a0a879a8ab70f9c07f869f0ce24dfa1f3c0ff0ce20ab405484e703c6136425484970d421a7c34386750c2a03d427791050f36147c2db86112572078c273869f07ce4bc461d43e781fe1854339867107ce16442ad81788c230e5449786108f3713645ff8a4d1575184635584d9214645dc3f487e70e3e21243b390dd0b2615647f7957b1875156e0cf914e894f1c54969443787d2585a0f1c69f172a078a1bdc61506a64c3a135c6a91875078e13580ff06f6185433891bb14ae139c135843703c628a49aa938f154910de28b898a84d7125c52b84e7015219c42a380ff03c617741bd80f50ece216c895886110161f7c431878b179a081c6118c170a1213bc94b86150d8e094c3438339062219b4333849f24660ddc1be85590b262f849258b2503824f7c5f98611104609ac21b8fee86f7295c0f180a9092e49744318821293630620f1c0ff03c619c48f281e30f36306458680ff0ce246a41b641e3892e20542ee879b09ce03fc05486870ce203d494b87670a12218c430886510ce20343ef87210e460dec25381e3105a2c1447b82ad14524bbc19d854506c20d8c29382fd05fe034c2ad482d83c603fc3388b05267a2f3240ac69f1622139c07f80a90d3e19cc38a80f5102a3074af88a3521f22ffc293882d031e27a2416c5050a0e43941f68bec902b255407f479b8d3e189c38a879b01fe19c458886230e011e6e34f862709ce1c5405484970baa03fc33880f50ece308c43188212c2252d488591e117e516762848a788ab748841b894410cda2b8a1bdc37b0b3a156a348ca591846294a04cd10b01321c52273c4e7092e1e6c6028cfd156e289c5f88bdf0a4e1a42273ccfd09ce301455b84970f36177407f80a90a8e19c41568b0317e220545ef46918bba143422b8690902b4c8c0cc885a8d7b1c540d544e789ce2f2a2dbc6ab072e182450744e78d3e303c60280ff09ce23c44c488f32c4614445139355271e2a8a273c0ff0ce24cf458144e3ab5e4b4207fc0ff165d11a6355917087cf184c95b437987a60ec21a4c5ef29fd066636588f881ff1a7c07f819913e202a494b80f512a61a7c24b80ff033234d42ea85b715060d2428581a91a5243e467295bd08be58020d4c50b21ba4c4c9b441998152125c2ee882d12a631fc054834910c2202c86e8199035243e440a41a98c0603fc60041998152218c4108349092e17740cc95bd01e9066605486bd0cca0d24430880b0fbe218c410880d10b603fc24b82c90d0e06a41bc89130bba18b431580d32a36077c2ad837b00661a1439587d908d213840cc86c486f3139cadb86c48353138c05441998bba18b431580d32a36077c2ad837906f600cc34286c70a8e1ca43938771233e06a48a9819907ce209235ec3490d0e02a4430880b252e1af263fc0ff188530f607a8c238d521424ad84bbba3f2203442884e10a0e48cc3328d8a948f067410e45b78b6e254e05480f5252e291c28484970bba1b6443287210692218c406868710c21f7c40586c52a36156c1bb86bd0cca12840d282f301fa0b9c4a98bbb0d5203fc3398c3d0c26453a5ddc5ed0ba22eec5a984229777174434f870f0bda2ccc2138b5388aa1512599c5cb0bda021404e94f295d308b4a4246858d0a47e24a9c4970bba0d2407f868725ba2fba2dbc0ff188616dc24b8a470bba0d2407f80a90d0e19d407a92970db21424431965f104256f461e8bbb180116de2db881581fe307a2dbc0ff0d3e312434f8497015203fc1a490dd10961c7c2db85d5105916de4a98d3486932ba424b8a470bba02a42cb80ff0d3e0d2465b8d030a2634ac94b86d9149a218c68e87cd2b9a205466f4349965e291c5748349092e164c07f80a90b6e2984600934d183d2cbe07f8c108c9f193c32880e708f92c962f6867308de5324b038653033e44dc116821c95d302a424b80ff0b2e30f405484970b3603fc338859315d216243098c4295d302a424b859b01fe310c34f85930c2619c492583ed0bda1614136963095cb147c4df40d981b209d46aa4a4781fe1a7c62445b78a26125c2ee80a925d2218c3e695cd01e90d2607f8bef02f32f7c2db8497148e177436383490152151c34f86750ce203d43b3886314462f1c99382ad17ba05e457f45b7815216dc07a8bde8b6f2f7c57285230a4e16da572ca470a1202a4270849714f34bb43b345b797c243e45ee434981521a7c1a48ca10ce203fc65f861b01ea46ec52485b70cea14748839657192916de34f8349194202a44d780f486930d240548bdf09c7142407a434981fe2fbc5ef8467069e))) (q (q (ReplayFast.packedGroup 6 0x124e2498925924a4b762fb8037007a4b72249c4932a2a231a249c8ed0926231c19388e8a51b43ac9614493843e081494688f1084e0f9c01b803d05720cf42498311120a1e94b03887525d323bc961892aa5bb0fb428d842a901324348f888fd121223c421392dd0d2e202448252dda4a622642ef88f10d2e109c96e92c707ce0ae4474833d040a1b443c888f521f223ba96ec37d00d601a418588c7007600f40d3926d1fcd4b6646c859b11b54a4e0209292a58f0afc1f350fda1fa443c65b52c38a4a32da960c5250c1a517a4a4c59912914ae62f48570a55b0ccca8a4ddd9d1637740ab8f24a55705b40b28ee89c47390c0b48e22a54f0cec7cd5295921249b617c88c6a4d74cfc1964ec78bae3b1a920c039007a4902746ce8d2b863c9a92cc5231f9949067da958d1d1948362858e8c884f109c488517785f2410a74fc2f91d3d447628f9056a14b02eca6c950889e71ad49d74427884e23c4484806900da4a242798039006e23d426c8f5f1d9238640ab88809f9f3c9424d8e76884f109c4844ec78a3e4472448c39722ed109e478803b007a3b1c929870b12564a5c486850911321b54430886510161c8421388ed112223bc87c88f50d56298487888fd2ab6231a448d123248e2244af888f4884f00dc01e85ed2c0e142401b803d113223bc36a88650e4251541f688f5084e147ca2b4ec7920a23c407a88f100d601b47e788611a623b1c90685ac9d8f23c47e788611a6201a403684f709c200e401e921f0b363b1c852849d219e1c5437190829f9f01a403684f711e2202c7e7859b14f6487a917c91723e2247290fc8fd241b47c44864fcf89c21a3423488f52be21c54034806700d601b48f885ad03263f3a8b2c6a90b3248ca2c2c3290b0939562f28e54941f01f406491652c7120963458a0e8f03151c412878124d5482e95386c4a3e31a74af24585841617e42aa428f8096011c2e885c9051d093e04c91f126060adc2f485a3049d0e361e6838c839b030401280230112022c2c281cd07610b1e163952a91c300bc01f88e09ab705ac6ad4b1986860cec58c5209a712026416e51ff80ea01e493c810d013254da8fec22d25c1360e936851c80af065c02b8d82a3eb0da41cc477b8ef6045a8f9c3c10afd46f60fe91f0a35327044e3839713652e8607a8ba0a34f03bc4a6519782624f328bac4b5279145c60328194831b03740c65165a79e024a0aad47102a9454e20c851ca263052400e512f883253a288dc14529ad441e0bd93e4a1ff13a494b84eca1871b8c19950b783f24eb20e1c1db038542be0bf818aa1471a04a95428d81ae0a3272ac2051ca9412e0a5916c99f733ec4e689f10a12276a67dd04b19f6145c697504b8a22142c686504985b234ea5ddc69717753fbe17c95009cdb01ac03382ae9b5b1efc1cc4bb981c62ee266fc5090a1a328a2a9c5ff0c06337a1bcc5510aa60de26c5d3011abf0f6c24049ed93da341a6aac9ef178a04046854d359e56056c6f14d3387b6487a696c6892a1d34ae7b88de304463e1a694c0f5184d34762f28da6925703d449548bf85260a7445f4d11ac7a2122681d2970d8120f67d586e31f351f4e41e87d3108d33f68618e6d086642da67bce67087242ba672d0c9217210cc7384abb8d6a122455d48f987e623e266ec62107d2114a66bc617009a011c1f491f2997f1aa487f4cb78c1a5902658c61b0d6656a240ad1d3102a44c2367c5d70d121b3c6d34c95a962545a3d8c29b0f62579a647c03b223531fe1e88005098200a41d74c3d8406483232fc3410cbd2cbe3549422964b058c5184abb809201342694a5994b2310c61285210a4a4aa2541d295015929f68ad835494b32964518834f17a929ee366871494b329645184a798dc61c5252ccbd514af412c6af4a53895a12cc78a4a4d813e02942f7913693d70134a4e49e98e2643224dec5072c3d257e217851f08ae11ec85e4955a1ee1724987495399960eda392c33d286509a66d787252a21098e13485b904c5209e30786868c0f181c10285e7104d249e1939164922717e4194820f270a1bba47cc62108a523de1f495be905b1f7caff42958bb2181414a95832abd20561e783b28fcf19848bc457b8d6215ea3cdc7152831173604c85cd07f257223b3d5cb0a051bee04c84890d6a50da368c4870d5e19ba335c3f5016e114a334c5db2c1a511232ec6690cba198c33585b08d3f15442a785a88a2b145492093668d230cf4343c6d10d0e19849de4687a312196c36842c5867a101a10cc2c504320c8a339d1370139197e307912109c61ea432d94208c13026417782eb03ea4c522bdc6090af516de30783410df5167633686650cbe15be19e94f5237a53ec8bc455b90b645e2273d2971a5a135c6934497813200ec01c82ec88e311c472543e7813201ac01d803900d24ab2167c4bd09dd078e04c82e91ab20bba07fc6b30c3603fcafc41a9a0261b8c81641798b42469c07fc56f0b1502a690595668133156c34f867501324c9c04c80a909ce078c26c86ab092e1a7c34380ff02f2293461e8c8e82f3337464a8597289e276207fc0a909ce078c26c86ab07ce03fc24b869f0ce2186c0bc8a4d14b203d42838523258d026605484e703c60f9c07f84970d421a7c3398671013203d40d4861b0b3a296429182cf0ffa16da2cec61b01ea1d9c43082cf0a46) (ReplayFast.packedGroup 6 0x19c01b803b00d601b438595150b5a0ad418682470d0a22a42c28895112e229c17c829b0b36402a342d1f10d921c2c01c951500760c2c033806b056a22fc342894b2956237a342c03900d61b2403691f10e1616b41858067056a545445f901900d20c3480492d880731b248f8806900ce01b4342832b032a201c38586e309ee1afc1858e6d0072203444288b7113e0a4c5ad480d80d601b42d6830b10fa2224446887b1116166c1498f84900f1a1436483e70cfa479448281ab0d7f24ac61346858d9247c4185801900d601b40e586850d6655dc2b085ac8d0b201c0358069061a1b248f8806d0b521a142f5870b0c2a194414892950d7e23a494a9501118d1afe03691f100d616a418588bb118222f42cb90608d0b201c0358069061a1afc482929500da47c403585a9101a1a14830480d8616230448d950711bd1a1634289488d7f0c2c035880700d20c3403686e309ee1afc94a9545116e24cc46795e91261201e0358069061a1b248f8830b003201b4194880d0e161b8c2d684f7039655dc94a88072a8a2774498480d80d2019c0ca830b065239b4035830d23e21b3401b803b007a01b440685a9252a41847bc8f691baa3e3411185590b09203696986c8900f0c2c94a9545116e24b44679251113d1b264038015111e01a403381950d920c2c4628039006e22c473682931d02374c7bd815d10131b8c7c04807802a201c472832b2a29201e00a888f059201a403381950d9200e401b806b12b60c3417c8e831baa3e240ae87818dc63e4a364c01500d2019c035895b0d92239418682f9032a3e62364c015258a22c4185806900ce00dc01d8e6d032a34aa342c59b0b2e253a2f0c5eb0c2a194228ad2d30b51005628a801510122424353878110ea1c8c1a086850d9217844069121114d1b2634289090616019c0358015056a1454404803b2342229caa686c911b51a16484830b00ce01ac00a82b50a2a47c440486850076547c403922f23422294aa686c911b1201e40489092a3e0d04353878110ea1c8c28a91f1002a57a446c880d2ae622923c0d4f710111b2619395148bc31a9c00a88091232125c46d455582ae3cd228ac6851219125e15d8920802b20241a08497002a1a9c13440159012125c1a0801504d353dcad68874802b1a1448686ad0bd647c413488090682125c101821f0c1e0c2c00a80191296254446f85e10aa2184ca8a83271236087479e93c284d3125c10f830b1cda202414983410406183c34286c90076553428a86ad12ae47c42f5894b12a2178413481a70aa2184c3c0891b1fbe3f841f083170ba5145640484972a9a1a14a7b88710f0a54444ab91f11295125e4048685092e14542f5951510fe2204ab885550522083c4034881892e2024a8a889711521a9ca7b886f101643c494b889e90ff125c404951510fe225c45482bb0d4e248243fc4972ae2545446382911012125ca8a92952a01145645689572ae217bc14885552a2a083c4718fef1239125e3428515115a255c2f788090d0a00dc01d86a7092e247410783250496238c1a094f705220be490e44978d4e20243078685068a081c49093c505720aec47184970c5b0bcc1b0451580d2019c036888711020ca431686e3032a13dc35f851510fe235c46788858a16490228ac06900ce0654404803905762484353888d184e145449946bf80d601a41868039007a246c4648e9f122918b619488090c5a0a4435f88079236232435382f90682487453346bf85222024103860f068a4f141b1462d8bd647c4404860f006e00ec125924d0402164c35f83450dea201c44288d925ba18b44674885901200e415d89210d4e22344428d811d21221608089328d7f2024342891b245e2324353868b05f2344435f4881915220241a08887112e1a9c17c8827a1da53da406c30b00ce01ac19582b52ae1202618588b28d330d1410388268d0b23c4349830b11660d0448486a714ce21b438f9597110118b68fc88ca8b0b22b48f888a48abf1804316451582024832249c601233d109e287853e861723c418584930b0a109c48486890d4e145447482052756218c430885b101a202c875868511da157c48286010b36597417286bf06ba464a342c80d0a8e1b24530868513b228ac47a859312064d34477455f806e00f4b0392e88a2b0c2c2c284931212085496388c72202069c4318515101a23b42af86991206166c2a8861f229e2412381c5e90ad90c2e21384931212161434492d110c2202c353830b007600f447e89050bd215b439d859324da1afa185c06b00d20c2c21384931212161434492d110b6087c36686f100ce189c300829d0e1a0adc6d2900d11d24b1c93645859132494c482820b084e124c4848689006e00ec01e86010bae1614125829122f6218c410862d0b26166c2b688fc8b0b109c24989090d1217d438188fc8927202448689251012124c48688850b0a227496e890c910b24348f88809092637947498fe505f201ac034830d007201b448b889b122a494c48c85ad110a166c0808ea49fcb109c24a88f09d2747c421380370076236444b88cb0416494c2fd824b0b0a236c148849d1191379648684932a2a221e1958898893b0cf4a064493921a202490f892500d601a424982c9061a069c01d849d05f23f9224ec039006e00ec01e82f91fd63f9c7498de50dc63fa424e815d110d)) (q (ReplayFast.packedGroup 6 0x8142f287e70621340e4f892c295130a7454444038bb220843e684032b1618aa364c69b26bd17d60a580e50d91153e105854f0bea174a673c0992399334e38592c4802b011c00a41bb833a06ea64ac0ef078e469c276d29709d9317609c813b1d05313e21994390e860e6a3fac0e107aa1fd22b2c19b04ee012c1ec856522be08a41f5942e8adf0aec34a856e977b026497f49198d1a246248ac3391229211e9e58629108d2d6e013802104391f760d1802c88ff142cb2287dd0b9d0a5626b96450a4211fa101c20308ca0a525a8c6ad0d5e305a595c1571d0d2c8e5918e1b1b8205646e74b2396463d840ae8e7c9647055c0ad8eca94db51fc0c4818501ae01ea0f8c04b03e201ea535d58708f50e361c691270725299e5a88459165527562328457137126a64ea89a908b226da530c03b26a631f201dc03b189e117c6254a5f8c523d9a3e9cbcd17922f3c3e98bc694bb00d4019802f1bcd295e293852319a5293e2978a5b14ea147c536452f8a5e14a42928521149d28ae13f926f0ba527c6439872128f927ae232938a8f5b12243d649dd85760c424edc5291fb117361fb85cc93b3150442e91b8939f56acb1049af8d1a340a4afc1a505e60ba24adc7df26b50ff63008205053a0cf46d284c9278620bc1fe49578d360aec3684691840a1a424a8c0772621253e2ec84652b69252e2f391869293148487596428ad316842b4494581c608d4a28493985d20b040e54933882a0e2a498d13727d50ffe06483fe925b00bc067857e89db04d4276923d00d124ae0689472924b149487e477b8b86172420891372919003614e8293164500262858d28800f0764006873f0156001c004877a815f10d405743a3830a0e8c0c14923868a4dba48ec3cf0882532a264c2050c020a745d69538888b0e3422295f50991246e330917a8943128436080fd05e60baa48cc4e12af1245e30985eb0ba511d623a8e4a922b0d8c924883692230f7424145818b0244fa486c5d7053647048dc49098bae4e0cb22486b867a4624436879d0e3e1b4c330886a908f211c8ce9198920b15947b845958b2a15da00ac0151a651bee00a86fa8b9b00542e64903802a27aa47ec015192923d600a921091e3005499c48ef802a47ba476c0152a9d23a600a89ce91cb0054a9448e3802a49c20d8c0150361237e00a947a91b700548d148d9802a48a246bc0152989233e00a94cc9197005489248c9802a3582463c01523bd231600a939291830054916482b802a20aa45fc01521c122f600a91b287d700541f548bb802a466a0c8c015032122de00a91568daf00548a4402d802a00b203dc01500f5026e30a809a8b7319fc33d8675177916ce2d985b912461b5a459c60d0d5e147c379910f248d0e3e00a83db241d06d60998116814301e420a80a1036a0e4a0dbd1ff00ea01e40869279005206dc1c748b187f6257a0bcc61302f1177e2ef95c0915b03d4602489980862262454c5ef244521ee285887a88e30fa423848a78a1226ba452c69b26d9221e29088868b5b036c2d6489f877647d201ec3f5007922760eb949e8bc31c2c2f0480f81324bca174c09905d10bbe04c82ee85d7026417546a381321a8a34bc697101d226e1e094a29133065ca2448978c2e530a44ac68d2975223e34a94fc862b170c18a46a18d4255b2446d59f1f01222e01a91ea91130264a26477f83ba1dfa443c50925b5221600a83df03f648b2440c2e129c5158e04c856290ff05cc09880eb096a002c673444d8c2e11bc2f683ed0a364424ab5842310ee3f6c89b844d222624bca2e809d061121f638f879d05764fc42d983108adf1abc2b7487b8d364df2406c4011f69201e7e38e4308663efa34fc53b1f8d112669891812c890e268f4926103f611bc30b83e908920e241e9869e85db026417647298e524a5c61384d714d51ca652f8a5d09ba298a381c0832919030e93780c3017e120423e80890c32531a364c01527fd002e3a087c3015a002c1cc4147828e4ad235fc02f01a21ca2342c1971ade165c0e345ad888202fa2c2c1492305145603980710b5513d6294938b2ad10f9e018802f1b750c360a4920886171aac26e93be848f091c697850f13e1091e286851913b5064e102960a817350cc17c9408811b3ebc1ae8f9880db036c9f3406b81320b0c1774069826a046201ec2170172023201dc46508b2317201cc015009248fa01bc1571b19005618588b3002a00ec47440158072005401e8339006e4c0c1f382b92ace1e94433925d11f900de01d8015006e4ab2033c51f25e100ee963801480330d3c52b4015802a0064185829b1165005600a8904803301ac034830d0616019c00a82b5006e4a5438a900c802b231c00c8015122100660358069061a00e4484806b00da0be401d855724ba219c39180190b5256741b0401985f200ec92e886110164a8c42d912b00d2019c00c81931f2d006617c8615061601a40368019128a22f46d78bd32c1213d449c8d8109ba3e4201dc03b007a091c38188fc848f1afc34a82f90b2623c494b920b27210066359830b003201ac0e5924a8073243401bc30b00ce01ac01b82b50bd600e436485852ae900de1858037048e22fc2c280392035091e2c286c923e201ac03685150bc100de01c80370076091c2c2806900d65454454830d22ee225a2c2c0390d9247c4366830b00d2) (q (ReplayFast.packedGroup 6 0x43e485543e796422d641fd83e688c7118c980809fa8aa027a231c5871ed60f7c6a994f1029e04bc0b1862709523e1c7488f991bc63bac41a81e5008224143aa83fb125a25442318fc88b0f161c7b5492b86d20eec1ce490582c612a47c38de3019e0f9e7488de31e56436c77540959c960f9c7e48f871d223e646f18f2b1dd624ac0f280410e6e02543a48fb7006e24127b5cf6b224b189c87c8d8a9ed751548b48f6b0dc61472887cdb703113dae980908f1ed543f60b1818ea1c320d40058754813f027c04390f6a1b720d4913947297470fa4b2c4a57944a149451b49c3a8aa1472111cddb04463df2499cd29138513d61a184f4904b1aa441244758a52295a1fec61708e902be06680ae828f17641fe40f381e6051a0ebc1d727a110b6098842c87e303745d143ad87e20eb248bc3d5126515462a88916886f185c21b4bb98cf60c3255dc13f1771238e55d86fa84cb181413241b3837206ca342c02711c5041e018810683bb0774342424f83f6093a472c09911c923be04c88eea167336c22c8cb4a15729447e450618672288258cc33f16313fee89b8ffa86ff3f041bf8fb6a02b4b54a4384d2a01703942405009915a309a800c6270e253ffe9b8819f2299070e06881c29ff708cc8a14ff7a192436c81b4fef9d7605647a94feba13641741ae90349fc3266caf4897c9d1b462c8c7855e9ac7358c7ed8e779fa63ca40ad8de0854f0a6c14e8a8a854b0a9c152807a9b933f4c79481591d1d0b5617382d505d5106e20d8fe0901b20346ef4dbb9d1a36ec6e4815d1ced36ee0ad81591b7517562ea85db15513ee67938ee702d23f4a732cf2b1dd605a47ec4d359a6a3f5a5d1cba311850fae0d183ea9abf39948554cf781ca357a502c3df22c515762ae8a0505363e1a2aec55d1f9133962ae8cf719c9399e7dc8e669fd30ccc198824105d93d8e06680d31c9d28ae1e0892c90bf28ac42f4f2380320cc2766c5d7232245ea732c4391cc938767b18ecd02ae3872573cf2315ce3a227f3c19f039508ce2fd82330ba53f9609881371ded3f8689b91429a2334447954681808e3f6c04186809e2f055c7004f099e2e3bc43148f089fbf17ec106824a9ccf40ac80090531e12001c7334f07a04e3c1c0658e64800f032c0034fbf83b63fea7dcce671eb205947844f9784f24512783cf07204d3e3611d95489f0b188c99f4f79863e0cca7abcec11c26055c7ab4f6ba28e3e1a111c2231ed53c1e783904f1ffe3994003c133000d3da61ae90149177083447e46818d0219fc45d4e93919e0baa528ca411d2611645284f6785820bb2771c04500823b8a79ec67b09f93b7610681909ad308f48b94cd59dce3eac0b38f26847f0b84125422d845a08fc2e94cad991a33546468459195926a62e193208487189c12149378c4e26a44ea845f134d090e49b8d68845f08bc1214ae782ae376a362c4670c462b9a361c6c30cb61b12765ca21067a28da548c29d1521154e3008552848b30a422f8bfe846309141184ea58b86569a74fc29b14cd283e3de8c26922b0a6c48a4255abde18ba110c22104aa283a71ecfc71c7a10e47dc4e4b9c9639d40998e829d2729045214e818c4e054422f93449cfb500caa04b5996b2034c0678dda9b7b00c4019802f1b793706aef8c26917703ec45d40d581aa020c6e093c69c4b01047124e6d8b5616940fb95ec9cc7113c22583f107652dae2338623253d15d62ba8b6a9c4b010c01f8e248097012c0f6807a821300c40844e4b826e04c476e41c38e961ce4a3940939c8a378c03e8092832f065c0e14e43a2aa53541a94e2f82d245d2711c1f303f20b9a5accdd301a23df2520c46508be2902590cf2b1c8a05947754633837a0bb2318c1f303f20bb22d7c6330b5e18c2049cde31d22024c7754a9185362a42543c29d05362a1a58dc21716b20a22533c6271636299c5904de7853a2aa26f2c4151ce5373e1de90b285df01341e6807a83eb07d41774dc1855a03026d1c13902623b926b0c04523e534c62f6962e9a5717e4a46824a931b0feca394981906a4dcc9f148d781ae065204ac3c301291d0e2198e5f0e86227a2b3c18126590e4e2b38392917b3fdc0ec900c88a305f4a37439f8966368c228839e910709d40f681ca90ff1a742f89543251d1ef661f846508be324a267c6b7099d1e4692b8e84800f09640034677887221fa334c6692556388a334ce2f1da205cc7944093a6ca024a2aecce5086a10c473145558aaa37ba1d6c62113010b0e16192c5088e264c3858d6113310b0e4c982c30cfa0eb42b08998875b17ac6958d310cee1ba434182b912c626344ca82050a361a9c18894f5130a1e943c88875130e46c437b89910a420eb44c542c39a5634c416082c30572264c38589991106258c4c68995040a1a9c18887a510ea4b0c8d886f7130e264429088bd165a262a16ac2d5034a220c4c986690372263c4ca898d0d16166c2ea855d0f7a20cca92953d130e25dc46b915a8cd30b544c981a51a5634c415c8963040a19a2377c6cb040e1814a9395e685ab0b5433b85eb0dd61c2c4cc82d50cee17ac3778d618a0a1a0c4ca898d0a3626146e08925220a261a698c2bf130634c433e8d61055a0ce44bb4dc1932a263427089889b030f542414d61867a2662699c6af131534c6695833b12b934ae15f89829a233f5c0ac8e908fcf) (ReplayFast.packedGroup 6 0x185c6db8f551c15197ea7b865f10da4a0c554519b8d121a545d85195939e2d8a8c9c34122412bb63dd81828fc71f8c4298aeca31f463c6754bad8c1e2eb4aea5191828e2b1a8c7cacf028e32628c5cccf092a2e4a89fd43d0c5e023c1f09612a14b327c5c58957194d20ee41d919ea0e75894af34391a27e49f2132c29b0bb209921c6c391071941c60a092e48af30d0457e45778d4e1abc63a41c18bfe16642bc857703820e54852457b8af62f4a65bccb723024daa48fc2bb123d197628c865c9df341cc83884b11df1461e4f28eae833344ac19c95c7033145f6436871f2855247e080891e9d4b0aa490d828725364edc89f8ea4a2f7581c8898436921b0ce4486517587e638ee71d821119b5387eb2394352329386e70f8e1b0dc637fa6a4d0a3058e0d2c6a491daa2e7145c602516fa1460b1c1a5929b1a93086414748019a9220023ebc0cd0fae4a2a8afc34b22a90a3e1fc83f7051e00b28abc33722ab51fc46f514da10a3bfc2589088907720ec3919572908f16f442351498bda3d54b0c8436a28f164c0d294a4a28b360c27e4f378e2a4caa207c0a52286106c4fe840f0bda021c21146c58bde0aa410586c50495197632e91a48d731a24a35936a86e71ae41b948378c320aa4a9142e3868a0b8c41b4f1d9b761b8c3c84dd986524e1a595cf1f16563762774c33106660b040d782ec9d073a0c6ea81571e353a7698e961c9adb0fb46b640b1a2de02c26f8cdf11d3a055c79b4edf9e3a05a476f4ed19dd23eb26ebcdd71e3e05d47684e399c7205b478e5127998213846674e7d9cfa11ea892cf810a6a3e0a881d3b30bd645f286dcda31d153fd60ed81e51fe943160648e449b0f0f4c6c381f0a0c3418450150b385f228ca832c33f06762bf2808d01120ca0d7481d5015998a13746604cbb99f2141c2868cef09ba32ea67cccf9202939f673e8d0f27ed42ae03b806f090142a663584dd18cd405664c84e1194d290652084e109ae2ec2520cb9f09ba2e9a148ca4105213b867708fd09fbb0f5496a464587aa551a31dd26f0c8a18eca6046538b8617243294625a57645746b642b7a6c6189415b4b1996323b2a15bc07501ce0adc9b1941112a13f4e1ec81f09ed70f2c1e390c4922319349b1464b81ce192c4884f658b8a172c3294ee19fb214e47e44dd782d205bc7704d1581da1d6c0814cf989ba135c64f4cdb87e63b7471d4a7591b60baa296c52f1a2a29d42968cda9967375c0ad8f1c9937326c659957f19f13d8626b89d09e9f3d3c4e54f5389c23d3e26e89c08837038420d94e89e5308b46db4ee99e52059c77443a78c9a0e9a0ddc1eb037654224eac93713a93d2e2fb93e89e230fb41f9847a8a9f18942a74b418a22142c5a046f396a21bca780cbab09ae2ed2686c3c12151337e66f95c51a193bb660e84d7181d128e270868d094534262e99137148d32ee65d85071a11396e34f8e5a9dd70264376429588ca141c14a4ed98a0e13844924ecf89ce33c4725c4dd09ae342a645ce4b1fad22ee1f988bb1c751a462f286908427084c47d49b7991614644db4ebb8e1e42223f3c79d0e3e1f9a72dcfcb1fa614e47e2469f9cb61a7a74ac0772bf93976106802c8d3f1a7c7e64e4b9c963f6272dc5350a6e3f0a725c5351fa13156631845718a9291631b8a449403296c8948a009c7717bc8da4e35869623a2716c5c30b921952710cf511d72055c7044e0b9b6e540a6f0c52525ea4b0a6b3cf651c3e055c76742f185e2396c89f4cc39d6e3d3c0ab8e0693ab27544d548278682209a656ce8f1bc2055c79441d983ce077c0ec8fdc989f388412c8e94975322347c94b39885218dc2e94b21867602e253cc6a7067a0aec9dc90f08187036c0614a559e2256cc7b0440d881a291632085d2941f38b412c8eec88a7185c2294a059f02033c6ef492397a62d7c35490f0920b0be45b047a58d1e1a345d4469990da1be2340c7a52965198e023804d0895187e1a18fac8b8f0d3c74c45a78a224c922c3c5270afb178c286845713b102ce30c80b3268115562f18698893b0ce4ab3441188ae4e32171d10312450a46522845714a9023630685e7040a50cc17187a50cc649ea01dc627011a00eca3c829108220aac2ae44118b8e189c38a91e08523189c3898d66807700ec884803b172a023431386e70aba15541159586807745a45ca808d0c4e1b8c2aa9289172a189c046855d046a0ca437186e70dca51e420882910afa161c8c28fc90c4e283c1f3803b093a32b22c3c3df29e22814a7681430d6e40542b8457d972a1b8c37292748abb169c980920309ed15569b18d1309ed0f9e1f390b308be325a231c1432305108621a84311c7509ee7eb8fc90a6e3f62137c26f04f6174a208c627011a0f6c87c83a6811b21dc04643e788ca42ca046c08d029a53c47b54171877a313a0b5cebb1c16055c7a9414f8aaa3a6a07acf4b1c06055c7594095812a03d40b3816b1c5903d671a81711db1025672e8f0102ca3d4a046d1690c4e29e43138f6b07be45a4046894708c6354ca7881430d022c842c386271ed60f7ca7880750b5645a404684631aa6050c340894716424c0421084111ff615f430f861d0ab902362318f6b07be354c31394f12b0201d40a781430b5644941f38fc91f0e02542328459184e03d4661808d053646bc1408b3887cf12a459083e70b0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6413443e786820cf4578429991761abc0b18af50682209c2db886f10da21cc43a87eb0f3a1c84391836305320a5c5d384dd05fe150c5bb88d1119a2e4424e845d0cda0af42bf84b90eaa045a171c1470c320fb499f826884ab051c15182550bd6352433282e30a4a14842f842e38bd619946a482e307ce17c430686ad1a06115c5a4834127191ab665384a5163d19961f991050c2e3e3433f88cb0ba517c66678b29094b0be4353882687cf14142878913194e2c7caa68abc85c71abc4ad82e311223032171c6af0a0a143c48982e3233221bc43a880b0e4659242f8919315850b8e9868bdc84ab0a8c0a382550a421b6c66683e7067a16ec5a48ca722ba183c10386650cb61a9435686f51a320b8c3ed8be3020212941be8d168db7148429285eb0c32333436d8c4d18ea316c1f984ef18ce456c94b832d1af22ad236dc5bb194e333c1f98ced22b6040456e93810f461c922ddc6a705f20aec19e86e1280d095615181470b76095436d82e302022374196891fa30e3e8a46ec3f31f1a0aac71d47e18422064236dc6db05f21a9c3f088270a1e340c594476193e246622ddc5bb11ba0cb466684ef0ec2467470d908111cf33e4048941291bb16ec155929b07e61b6c17c87e10a1e340c5f947e1989a322419e90ed25851b6e653850f0db51d8666686db0ec2340c9948c988ec3316c8c58cc08db7329c63a847f199d16ee2dd832d192116ee35782ab25360fcc2dd84dd2c9229e4424885321d61c848cc92cd0a1e312a2ddc2ab25360fcc5f5850f17ae11fc5fe45778a1e340a23fc33d0823183420843e798ea15dc17c8827162d0b8e6338b372a5e125a134c32d222d09564ad86af04aa0b8c41382f918d5095658a903914f22cfa101c34104d1051e0a383e70406348c1518cab0bb2119412a833706961ec45a642559282237a101c3e718320f9c0a3820305462e142ec846522aa0d2c36d8af684070f9c0a382a308fe09542929155069616ec5828be104062a922ddc32921ce32944a4425585461804888891f271a0cdc6ec8255053a2a9212ac5410ffe2084a8c82550bb62af223fc2a30a0a143c285930d1912149488885f087cf051c23f83e717860c3c52c895b1a0d0f9e0a3847f07ce0a8c5c785d908ca16ec19b834b0f622bea2ddc47f11ce237a1f3c14708fe0a8c65e85bb10f620b43f0845507ce1e1487395932bb516ee65185d908ca455419b834b0f622d0a23fc47f0b7623741518b890a1e237c5d2833725f116ee290895b181511fe29086012c8a21c443988210e4211fc15185bb13d614fc26b8b828b7714142878913261a2a64740920088ff5914439872110de1f7c290911110f616ec2f889eb0a8211fc22a9593163911fe2dd847e8be316ec2878bde8b77146c1f6953f2a562c0a0a3c5bb183e0a8c2dd85f1175e2de45c28601067a143c0a385d908ca4e343d88a9b0a4a2bdc2fc82ab0416561c5c945f18b7617c45e646db86821ec22f8c2a30b7617c460c8601067a245448f938d0a4a1d8436d8b7d07e625b408085030cea19ec33f91671d8629ac7484b7d88f633047e4810113ca3b0a36dc6db0dc625241f9896d0202140c33d867f22ce3aa47428a6b92a2535a4b6d18f22b62cda4a4c47b19823e7408089e51d51247e22a8ca508ca564c58f47618c021d84292930d08f6329466081011d811d8619e938d261a32922f8c2a3199a16ee38985bb222a32f43b08bc317563c045c784650a8a1ff43ef880b21c62f042f8869d12da2f123b0c7130b76445465e8761197a21dc72584ef21a242146d886e7065a247c68d846516fa43041058a6a8ec3320c62b8c6f08ca20b22ddc713222a16ec76e89488b771c4c88a85210d5e16ec3b08c51187e143c448d64926264b323b0c6af2c8a21bc40596490ec2314a2ddc713222a1abc15d833d0b76202cb2490a5187e1d8628789ea82bf1ac444841078a36148435786f725f221b443988750ec21c8439185410a7e0d8c1b0845501a6136c0f28f4b011e057c0b088d1020d095612a854092b7142c4ad4b7d922a11945a1882d90f6135c416447f88ca117c23f49498a4237fc26b92f90a7e0cf43fc894916f937fe5d289eb1705256e43d84d712b527ae29089eb2c8932462908fa326f22794643cdff1d5e055c7a3447f9922321c23f8c969d833b044f28fc4a34b57dc8604ccd8a1e142c64c4ca5994a32242328ccc994b117c6524f5f82ae3d7a8d1c51f08be4afa80ac111092244626eac4d720291a061a286812acd32e622b8cb8872f0e5c43d9331226532c6658862107e637542e94e158cf64412709ce150dc6384a55fce17157e37ea45dccd70556146c45d455598ea349465385551691468643b91aca33f1a24a35515d98ea125c5a44f818e26445276ec50b0a1e2e0a650c511194132f6285850f1945247e3658cbd123e328a68dc6cb187e247c683469b8bf60fa45d98b4b127e31dc24b8d1b22b23e0476e447f82021a6c23f5007a06e401c82f8e71000e3c52873c20f220a0ca48734ca18a16143c6505143895a12d477d4f8d808e01342294f81816e52ba78cc5fb07e618748ac95a91bab084476e442381460294a748f8d127a0094011807300e2195c30995310b510fbe95d842307de457403991429ba73c647c0815b1ba52b067c98f1b02b63752006c00d15812b6e1498adaa33b) (ReplayFast.packedGroup 6 0x123e22e869f06e1117622a8e5b0dc63e8c29c8f9e8847041c17a43719f8a1b8c7ce42f7a38a417c0be84b11ded0bd614c941f14d60b1c37190412c5640f2163d05b20aa14e482742998f023e220b0d009011a54ec0b0801906621e6c163851105310b1e1638c771a4224545a542c788f60bd483c851f058e318a17acc5519720b1e670891516690a660468019066254ec804816108f64c9443082c7194a0a62163c80b08f643cc3de82998e2a41f2147c4ab095d086638a90c682c354ec804808d02c2006419883052a6a3e2482082191952334422b903b048b3a54a6b42198a3e2ffa0b0c08d2a764024288932510c6218442d87cd101644ac00c81610a222fcc5e68be122520f8c6d785e308ae2a942028b05011e0d443624161a1e62ff40b08bea820f0be460d408d811a041c5b941618a3e15f2083c08d020e307a0a3c619091d041e8048107011a144499288610fbe21ec6084107811a041c624408d811a041c80481472a7605842928521172505860839009028e54ec046816117662e142be8b9282c354ec0b0851116c21d8465b8b8a82c32e342bd8b9a828f0234804845d011a041c804814716ca2dc428886af25e224244698ba511ea2bd430783412329051e08383311d7502360b08107028e0cd4804808d2b7654ec12285250a4224a4476408d82c2041c0a39009011a1444992885b2256086429285212a760b1a10cc1072012051c0b0808d0a224c9442d912b21d61a541628219189a15f4a9d856e8433041c804814702c20234288932510b644ac87582c5233254ec5e4408d811a54ec66c408d843232a463b8adf067a0234a9d8cd084331abc4ad8ca118da0aec19e84970dc21bdc3d487f910da0d8c1b0853f0a821e7439280d305ee0bd41e38ac5115622bc4f5837082c3041c80482190a42051c19a829902c2455447695bb066e228449f91c31171058608390090432148414c8525028e0cd4147932510c2216c43287df22561d8c163816118ce1c9456741618202058404791050cea121433d867f22ce1b2475883772c0e1c42163cc5b0e4a2b1a147c219020e40242908c770b76349210cc1070e1e041c0a383352111051e0a381072012108ca9d821922de16dc122cca1048a1abc14793250d2a216ca8790eb23322c02147cbed0ec22ffa10cc1072012051c211953b0b6e041c8048147084654ec10c824597c22fcc2be8c1c84333284a9d86af0aaa08642a082450d2a2424a878b0c848b09146204219aa760b1c1a5952b04321a0c14785010a0a22443de85408aab1fec3fc871f21d6169cb228c408847108c400916f0aaa16de292852117e515562aa85b717e6307458293250682516a2dbc5550d5e256c5818c0f0d2a543a211c42307da0c3c292852114b2140c300867b17e6455478c833716a2300c4e78c1c8847108c2db895b1832444458245b79606444460545558a22142c607442387da428ca95915129b654fc2fe86f30a0a21b4439871f0e42169c776853e828f041c19890090e1e36847d38147084616dc1f9926321124a6c1db852120860be42aa45b79d7614942908ccf0b76316a2bdc50f0ec1108e0a3842319ae3d5405b84b990ee336a211c107201250a42828423097204042bd85b38a4a2fca2bdc331123d15be6688c5b264a0cf442d85b32256277225cccc118ce33bc292860d05760cf434a8bb70d31108e290895b08464664436871f264a303a211cc590ade331a14cc5110a1633ba0a3c107028e54ec083900906621c440a390890a4236847d38f7713ca1a6c75885110202319c675890d166d051e0838711020e0cc48048fa713ca3ac408090890a4a14846604107a012041c0a38b728467202c87941478466041c0a385eb0532146c76784ef0af612e437186e508464acc1828df31f223cec0ab89e51d4115ee19484b9a5660c1481e42998466041c48982990971139e0319170897332f476784ef1eb63f2c9bc89e51c2e0f9e0ab8ec48533041c14c8c1086cb55748b64233820e2dcc0838c1f020e08cc767836518de321443d82f90fc50d969d383651a162d0c17c86ab0d824bf46d7436590f61f6c3f2912b0f2a36bc5ae88a48467051c30c8233020e17ac76784ef06ca0cb46578f9f13ca3aac0808ca301222b5a1b2c619267e0fcc9598305223a3002119c107028e146c1198bb5178a445c26e832d11762e7428f8bab09de0b8e28590cc8467051c28d810710ee445c1968a3d053208cc63c8d272be62d3214cc50b0202139c27790151d8908ce43b851b222e0cb451e88bb07da0a6462382f909ba1aacb24885110a6215440b87210e460d94171861304663d2c22a85430a3e3322171cb430672095c2bd8c6485330a643558c468533342c17c96052c9109562778f9e820f051c12a8107054617ac6a4866505322e145d8857717250a6676e8299097213741a08de115e5041e12a8147020e0b8c1f385b716f223545c28af7040e143c3078bad0dea2a6c3fc82ab28fa45d45c945b787ce3b7425cc6af0a421bdc439872125f24b345d342e3828e041c12a82e308bb14845b242e396ca186476e82e307e62904277926b21010b8e14c84dd259a37843fd87f916ea1e7487582c485332e2c3b08b98820f0b8c12a8147020e14942909117172622ec19641078a36041c5d8930d173e2e4c134c50b2651041e1f381070a16)) (q (ReplayFast.packedGroup 6 0x1c2668827236e49fc87b877b095520b601880351d7d13360e7806526b2001c03281cf099a490c1f98a7c899b001c03291b70999209e89a938924f201dc1bc44cda0123f642668f9887a70cb47d343b18cae19541e98613076112ae03280071ace1f942554817a10e38040ae8eb090033d247588159210d1fee20a94868fcb370495985250fc743e435647dda18a378a3edd09d212e14e484846298a7217c631490d68b8b1714815405180a217c2364cee1225e322a33cd12f1a2117168118e4f203e1d0c79a44778b8a493a13fd45521ee43e413ece2d15f2497a08fc3bf078a427a06fc1e91f7d01960039169000e09fc03280e328f217042738d5100f604841bc4065823e019406f8f1d0e1d037e364827f0c8618e443b80df08ed047e00380650d9209fc89a911f030a060c9c484cb0c8618e41aa811f0cf2538413e820f2aba49e223bc4772a951e8e0cf95dc895f14dc7c7427f84fe12ba3cac0e112611e0631b841a899b4acc29286ac84ff001c87c90f70f021e5436487db0dc609fc78e8d51048a09443d143798912132c1bc84cc84ff17242e189e504fe49e474a86528fb7019438743798d6e210a13fd1352712060c0c284cb07a60de408f86b7225a0ec42e98025005209fcb1680c08f0301946b8879519fe1b2403280070fb623b43c090f71eda43e41fb93ef0ef615e445494df05e11f6e364800721ee0fe46a286528f470bdc8044795800e0194546870e8adf095c2b742559f3e09547d1478d8a7237723c0d4552bad1d8e89a81828ec32a4461f472d819a10d494544239bfa108c7a247259ed60f248674497892e2d8a37bcea30dee056c0ac8dbe8def372c0ae8e788be3082c2f8824a8de72bbc17c8b0e8dd732cc7d046db9e3e056474346c980ca1c4a362c4bf24a91a7e34f8d5e8d5b24145fe469f886210d47304421884238f2046c0db01191a6e29c8f7e8d33368c86d81351ce914566c385830a2919fe33f8fc3078a3ec233fc3c707863eca2f8d3410e5a0a122dbcc5d0b6d0236220808c8b6f3e4409b8e8a8af333a498242f785ee321c29c8f431bf6055c755456f84b6392217bcf411d52055c6fc4151867a15e2032c00700ca1c2c5ca4065800e43e4032800705ee1c542b78a8d08f6054476e83708adf2e8461342f785ee12be8b4800685ef1c5437180070d6a047c03283051f12125c080c1011d09047e93c81112712047a12ac5391f3905462808150811b0f3c2404065800e02340be8064839f2e54003408d92aa001a032d3f909e5001e0468065000e402412a81cf14820bd62778fd0839f479433d92d30a0644141f690df039d0956003808d201206ac0328b6c839f47140be817f283e254c1228ce5172612bc17b8ef4800f095400381cf0dc640240328a4109de3f2c2858b6284ab001c0e786e3011a1c2c804806502c6139c4a9941f04aa29ac00c88fd065a008c10682f506a205fc0be93fd261a34ac2808edd27be3c1a17ad2170a023b7452091a484ab0a8c00341cfa012019412a856f011a001c385900900ca29ac4a9941f13ca290483b85010c42073cac993b702fe0bd22b7d117000f0234791800720120194182856f1f463e245b2851f2a7612ba2bdc133244115be0329009000e507c76e851d148241fa2aad08109663bf2003c08d1e46001a1cbcff31c99001e804806504aa402404683050e2a18540328163283e17041f684ff0a0629044f286750cf619fc7558f43207a0e5c15688a3229e055c77d817f1fce37ec72b8ff908ee001c80945019d022e5a12aca4104a912be4828b9888ef037c8fe89fc8847055c756440b8a1620b2115cf95053214d47c84161860a3e22032c065011a0c1420592d3201206ac11584ef08ee3b848f2846f02c108ae046840b28324b4c18280650356507c27385c103a2108c257834f02fa0cb419882ab13ca11dc30a91e50ce219f433d80fb045512be0d591c508ef30fc17c8d1f20b1108e0d584230bda479433886eb0356108c8f2867b2289108e8bb8c3e88170c14032808d2012102c21182a30e2a0cc419a8615069e083c8eb44239f120be408384ef27763032205c065011a102c1a7842305460cc2211c9e500ca0a8c205817f283e0c1403287151eaa0fb427f8423208237c481e84192c55108e17c8423020e147c5fe440b80ca0234151878d11450fae89a814511ae06220b0c6a51f320be40b0422b881608d411583eb1ad1102e2fb86e90caa17842058477082616a4117857089573a9c79f81571bed108e17c810712b6303217ad41f27fa0bd42118d1f053640e2211d03d06ba419a1cbc13f25c90bd66f48e9680cb01948044161820e2ff46068c390a3e0e5a032c161011a0bd4277830500ca041c7cc905920be14e4829929d0489019618284ef03564a74211824513ca019461f8d0525790196a0c92d30bd618542b091c50caa19c433e867b02fa038c89e86eb0a0603ec0ca89450ba20fdc1fc80650fb9108e2778fd91fa2147c6ea42f585ea02340b0870b199a0c1421142f5811a058438584af08f61404a0f895305ea143c255854105f22faa2a0d0510a6a4132255c7bd0a7614dc17c905685eb1c2c17a82f90f7a12aa280c4ef091d12be04681610e16188418284af14d6073c0bf8e151b6512be277845d0956143c2858cf9193e0be47c844ab85ea20b424bc2f91819) (ReplayFast.packedGroup 6 0x2a48bc4b3b8e2a47b2534c21511f5251e19e957292070a4c3c34651878e1e3a2e2c1db252500567c38015031d1346980961a839b01fc9e4414f96764a2a031c0db123a023422085ed039900567c38015206d01360038976802b2e2c7788b9902c6053c818814d1e6a03bc0268e4f008e035c00a890300f640ac81183d7096a407c9cc87c70eb20472026c14f20622e2c778804d095212d481183d1281d0136053814f2062058c02683db07ae0f442e2404d97163bc479a814f206205345cc8163009a01eca6980c7205610d4945873f0ea620d45cb404d97163bc479a80ef02c601340319023087213443aa8a69076e4032268c7410f864f6c72f889f1bde40ac4a3901e829f3cd45c58ef10962058c5d0902b17163bc407780690ea21d1c07284d5032a0edc6a8911b201a053c74d93b527c6465c6c69035203658d41648fe30826360475e8e950c2e13443284ba1896214e464a4b9f859222aa5bcd30d16f12e6e03f815b1c5d2e662e08f8694d32e2c778813302c6046425a9036928f1fd45348617128d2e5e6a98e9a829f3cd474d8159029e133481a4b918592001a5c5c13f031e06545c68e9b1e6a03b481b80dd01ca053c5c5902a971f04fc8834b8d81e2230a5c5c16302f6393c7b18081086a05560aa80ac97130f740f84a3d83d235824a3c0e1082a28f2266cd45225e251c26685ef00351b5e0fe86d6970b13bc7704b838bda0fa430b9261129208b4a424b7d893213a25bcd21909f90ad632682b487bf0f7c03d81fd2c292dde4a1923496eb42ac095493983da24e2455c8ab10691e1e2f292d10f0e08925b9d19f1a392d76024926896a3250c0964b4b9ef60ac459cd4f911792cc6194816095930a7454f41bb837607ac0f9943e95131a24353960e92bf149c909491b867e138a41ec83d1f5d20a63ce871f12361272062d2e7151203121afc8670e46218c3c2822512be0d7a350c6a726ba4e7c919400d9d3e20a4006845715920a4c598429f80521a820a8c29f02a124e69ef8938966f144436a413d82c604f46e44b35a5a20a748e0415182a22c4a58fc2111cb9002e066843300152c760c1818506a2030258dc68928d92c5e30b8e62868f28cc1a38bd69513022c2e9493d85362a223f2c6150fca24f253eca7d10d121de2ec88769297487417248778122252ca1a84048aab3be48a18554847f0cc411f8332827b04f4334401b90ee006a3cac8770f291f9643b87e48c7321dc31c46c590ee1b123c0c8770f012c5643b907095f721dc658440f90ee103a57bc8771d492bd643b9102856f21dc15b463b90ee18ea579c8771cf92bc643b963e842721dc10948fb90ee23ea116c8770459106e43b841a948b21dc5224adf90ee478a562c8771e51233643b88cc881b21dc2064ac390ee2ce255ec8771ff52a6e43b8ffe953321dc9ec4a9190ee552a42fc87710bd29f643b95d294e721dc972423190ee08c2117c877045d29be43b8ce694a321dc7214a4d90ee2c6a3d6c8770f59159643b8564949321dc939422990ee08a2061c8770185290e43b8bb8861b21dc1864a3d90ee2932339c8770ce5286e43b93a483c721dc0f149fd90ee52fa4f8c87714791a1643b868493d721dc68749e590ee3dda4eec8772b0d273e43b914e934321dc94d496d90ee4632141c8770505256e43b8d5892a721dca64489790ee225a407c877101d252643b913684e321dc13842dd90ee0b72168c87705a1251643b9480898b21dc262494390ee44ea444c8771111250643b8fda927f21dca02493190ee4dc2427c87713f9200e43b884e8ba721dc2e943498d4e2652093c803295100ae012802b07ee0642052cfcf1e4101be9db80a3014a19a4010806f024d08fe2f7820b055208fc1a44929a7624a82354c6a9125102fe3dd9279022201bc0108491220a02fc33449298bfe268248fd5551f9902c6052954900e202c2489c33d130524366eb8ed084df21dc11e826e850b1a4c34489ca81634edc05180a5050a008c0584909918e236c1984905a76e19a4095959b025923d60838b6491e3148493b46818c1e1a02312d56b0c49187e294861e8e4b115439240b3855202ca46ac13311a9237628d8f4a8f4b1a243d24645881219121cfc3bf073d23560ed830091a705ec99648d1800e062a466c2311a1122f62f5945291774a5c85448b99c323d7c76444ab998603d429d84aa83974f7c7b381ca915f40842598eee84fb0fb413e464f81ce193c03c82ae85231d5403441cf8522073a455d373085922a65238f67043922966ea912687cf385c1f38f5a91433fd445e48918d4e34b243ad0b3142121565878b0509ba2c1a429ca330d4e28da268c6e709a1146628c850f0a22292228cca430a3229ca00dc0230036008410888f090870f3c26647e58bde1854aa580e11ae518e631c8d688be3135c60d45c78e523f422b7cc3f1a3e33d2266c419128512ae7a68e0502ae3ad21f5c3f31d290f4e2f693e8872f286c6b642ab87920f1c6e741cf94a229ba090c03b09dd027e2b7839680cb17c48604007860a001c03281cf13ca139c6a885c1013e0aac74c84ab1b6a048488742ab839e001c9fc8d5102fa0de20e7c09f00ca001c15585c707a5027e0038065099a073c1f58e990956037404f477b8a72414a266c00700ca073c74c82ab80ca001c7cc87e51fb1073e0e782ab00ca))) (q (q (ReplayFast.packedGroup 6 0x11bc2f68f5519ae10dc05b822d0e160064622826b187630a412b941d0d6a0ea40bf811d138610a208ecb1117b223343058549185231141ca8c0f252e0474412893118660b3c39d841d1cb5095e5888c3b0c161524622826b17b210dc1ca85ed07d245ec8898c1d119a13744128c330e760474607422d9eaa0fa431091e90e0e498492181fb272a08b48bd41a79c2a03fc05a8621237636cc2b08c29066e31141358c3b17da069c6198b2f181d069e588860b0a922f642f486cb17da31146148c0f0a0e047404c8257034e20fa12bc485264d069e04c82c917da303c28385570cda0ae415e876702f22ac4ac885e70526081c36587830f121e7cac78c3d248a08942df808107ca22620bcc36f260504763658c4516e254d4918957d1b5d03fe31086b301fe04742f485a10b1230ac2c5411da5a61c2c05a80ff0c4231146198bed18520e3460792971776141c1be8593269a13bc28e90a081ff4b4c38580b51852311435985ed28ee30749d484dd01fe202c8788b7115f602640bc897881ff4b4c38580b508ce0d3c3598bd916221e7c6d78b71013205e43c48c45185251dc60e84dd1eaa05fc0c080a7086e11bc1fd890f12160cdc313842f09de24bc18c8fc304ae3b947c8867f01a60a5c2bd40b58d9a02d4253811d04c62c3c344825d0d662c1c07f8aff07d217b47aa8437016e0eac1d281a710c218b458141a7960a22d440584690b262a6c0c840ff823a1b3405a826304ba21545838b0f160a1aac0d380990bc643d4286886116361f7c2c980ff1606438c584425d84ba098c36680b51616129c587811d160a1aac0d38099003218841f485ed086e45ec88988cd0ae234c442a8b090a0a0c1a131c6cd04c3129c8ea953a84bb1b34a9d41a7823a1b342538019000e0c1412e95e306a202ec8ea86710d4a486c19781bb132a09840d38861179a2d7c1198bce834f1b1c344826110c2202c13181a72bbe304c5b390f11afa410415d828e834f21844058793034e0b1e003897a834f0b34b2681a721e6164ca528c1484c72a5c55396491549098634492d121ea2a7a12ec0070d9a02d44bb423185f2074643e87ab06c1047636684a7003202d4a0e95f1066e2bf45878b0716064e4494b886110b61f7c3c9880b22560474577943305f20b3454288950d8606942ac85ef06ee164c2b68b08823b1b3405a95f1116a1bea05ac4a7201202d41298019179623cc60683390d12047460385dd24ba52e4054886116c60ae4333880b21f2300c26e84690d82164c2cb82f318121acc92593df05d2006c199411da1f2129c05a8c0d0032402460186ab09ba30343448bcb040e23cc00d8aa3156e1ac205acd29016a507435a84a7046216c42ee80190db221843ef811d0c8e11bc9a681d1066e177426a929716ba097208ec2310b62177405a941d066e1ad425380190c42198c1d6811d252e09765eb94b911ca2dba08ec25d023a155c2ee86d910c2202c19b86a30d260fcc3318a71089e12f436280b712620ae4054892317ad09761f9844f02fe270c72d411d87e62cb205ac4a7046216c42ee86930c4213bc27190090a121b64431886110ca1e2c3ef8721016a1acc2338b530a8a0fcc19b85570c4e10bc0b18a71089e24bc053817f03023ecc33f8ee51e4a0df4077825701a611ac3ec8753023a351c2e742579efe098c32495d8816b08c42ee84a720121b6443087df09c602d423781d0816b08c42ee84a720121b64432872110c21f7c431850909c613bc3638621016a07441f4847122f617b455e825483a314243499327090a127c1be8beb18462f9a05ad00909c6155c2a385450cc6129c27782530c42058c6a885c1162e02d40e885a900f64c540bf8b8f025e05146d9867b1b06424c8018725058e3c2c7628d470086097412b81db04c21d3c411902d0f1e0f845628e168b63490c96984a709de138c804850921a214745c1917a89c74a5c2f88c26846300642d88bd1094e0064475869304620cdc00d84e315391ac61498b73228e1e1a2d8c4a70d26081c19c862d10c2216c3ef880b225636bc188866d0572199c55b86b1184230c447f8b690f5a14242d889af0036173c1798aa901fa0bb414981a50f0d1ac6253862d10b644ac55b820706720c44333866d10c2202c3ef83f3261a3e34282801b201217a4349891909c62aba316d621272224ca118c3f3094e18846d98467283a485c338867b264e45ec8a48ba304624ae22d8cc1b182a2d942f480991231129e87c84a70d7a310479b83510d7a00645d78c0b18320cdc3108693090e30945868c370a124e4410386b1111e16c4430886716da0ae43ef87230b9e03f41f9862d05d60bb40d2822f12062ab25d7cc7318d231f452c84d70e2a596a56ac1ab201124c604c88cf0ecd08362fd820d0ba51af635e9008902717ec49843078bba165c58d4267838245fc41980bb060e554410082668be717cca4143078a9217fc2cc81c1102645fc183883307c22b5205ac0e5016a2c5a5d6d2971ec12e8e889841317452eae2ec846520e636ba5d3cfcd239642f225cc615139d006e2f7801b0971101e3d08871080d132630085db053a08146d284c9105e44fa1a3c347188d2e96af3897697330d0c5ed44f588ca13d24a4c94900792bd6158801484f309e457a413d9ac604f25cbc32725d52e2e35a894296ef2ddc261931e8153) (ReplayFast.packedGroup 6 0x3f0a34dc6910cfe1c2c80483fb0d36298423d8bd70d3e22ec85e469f8d2213ba34dc0b10cfe1c2c5ea83fb201219fc385869108ca13bc34d88bb174d1a6e63a8ba709ae31aa348d0f90d2257c48048a210a4e2f22348c67f0e160fec23d8a612be2519a32ad0090caa43e4286869b26462194390869122462f2234dc6910d36161c630469ba1f21952348c6552be2288232acbcd20121a44291851f144202c432a8c608d234024286935710ca1c8497892cd18d519563388bc884f317ac13c85d50ca919fe5eb9009283219fc25484dd2cb6148c51046718d121374338467fa5122f32338c51f246d198e8c092ce8c5f45f4b22461b8c4e0a7457a460b8c4e3e022fad009175a3d3a2f9c6db1f550fd610883f50ba517c674a923a89a73e447c785391f290e1e353935d273e26ba0bcc6b5260655bc0bc9487070e134c6cc95e08bd304fc91d422b9f12048411545e785462f7a2eec007238d175606d885e8b9b034c91042cf8c020b3a2e2c09906561c4c9a741d1867607421b1c339053620a43d583628b7f0cecab945b18cc2196ca1d45af878e0f2c856438f82860e3a2d5c4912209168614d80148b2f13bc72d4047808e24c200dc04700350f7e02383de8b2b011c472458b808e2c7a2c4c047121100ae023802a8af7011c53a456d808e17d22b0c0471c6915660238c7a854b011c152453b808e3a4a289c04723790e3e023838e89cf011ca4a44d9808e2212127c047049d135602385cc897b011c46f449f808e23f2249c04711dd121602388ec862b011c18a4471808e23a20d8c047036111b602388da88d7011c4674437808e36d2215c047119510a602388c887d3011c46343e5808e23021d4c047105509b602388be8323011c0c8425d808e4582016c047005901ee023807a84af1854113c0471196273a106c0990f5908065198a2721f228a426c84870d560b7451a90090402288caf5850708ca28b4ad195fe8403402412e8a33144e43e451484d909de0b7451a85f722b2080410689f5053a089c2c9957704da063c7bf4227853a176c86e88510f0a20842d78455044e023c46e420d85ba28d42fb86b31466188431389e52342280c1068a212bd2095c508425d9466289c87c8a2909b213bc34686210c4e28bc2cc91652a6621444fa8821129e288c4f291a1140641841a9829b212a097480e42dd8d9a0b721d2c517144d0b7694e86270e290996313871503670b742338337069e0d4430d86b3000e06cc0588a87154209943d7836284cb207c58041b3808e189c2fc832b0366095c132820d2a1a0e94462420d808e0fa48ac820d074b2d5c58f4265888e2c045e4829b040e0d8c3d782650a362f7216ec0070c4e0e9405883a92be213bc8048bf317fa13742cc83e515420cac16e908287cb54cc3468bf087530e940588019075217fc5fe8b0117922a842cc833910750eb62e08d510b550eae7c1869b1ef90ea6003862706560b74058862717fa2c042cc829b1f4a4ff480c42dd8132169449483a9260606e487d942d00ea0b721d4c5a512524cba1d2c0b117f10dbe22f89d8809314447eb404789ce0dbc02380490cd2224a1c6c4dd0a3e3f321b7c0470092060a197c6150ba50c6686a8a5321710c1e14d8ecc85d304cc2e242e78a263012167cda5105e124a166c60d0d210a5e301952c851f1a7c67e426b85622a5400a4267852625ba131cadb168d098614d8976816b409c05a9028823b14e429d903281ff44947bf40b58a6a4092058c0ff2bc657c405d86710d4a1acc05a8627094e402408e95650162265461c8aaf053a17fc2ed8205045a2fac47b8cdd08da11541ca91130c5e17cc4198c3122fe1652116d55f28365462058c62101fe57c41a895e30d6602d42778627094e559408e86cb20121a9411685db04ce305c4c884dd04c202c45f380910a1e2afa130d00901fe578c35995f10c42506405a811d0d960d44352822d0bb6099c60b84dd0c4e129c27795650ce202ec47b83e90bee3374236841b222639b421585f30dc630b42cd9082845b188407f95f106a2578c35980b50c4e129cab2811d0d961a9405d8aab04ce17642ea8a9f19ba444c43f411d816a189c25380ff06a2069c08e95650459069e4ca81a717ad08b64b18a9d034f249c003411d816a03fcaf186b30032592cac98bd3072a115414e81a6816b03fca0c80b5023a30a43858c24823b03fcaf19419023a08b43858c3f2be2306426e933b0cf60fccac984fb09de456c861851b14d63e7a116c26101fd047605a8007132e001c07f94190e16264a07fc0ff045a001c4c9822d000e006408e422d84d608b407f84a70c422b5487c83f3201213bc131828f052e2c3c5f58c0d0536143c27181a8852f0a5c5828c03199a0a6c94b81a8852f137414b8b0317be0a6c28781a8852f1374285829715fe0a6c0d44297890e1aac26e85d908ca57ac2a287ff0ffa2084ad195e716110a3e4c2898912ee262c4ca85d908ca141c35584872bd6579c4c795a3106509ae87c80ff094e264c2778c0b187e306426c822d17d22c34483862107e6098c1358e0b155a02441498dea84d717e419585d325be1f82131c09926c60ac46798229065650b416e82e684bb344c8b1425783660cac444422d81fe129c1f48b4e834f166435488110b5d04764bb8983132a57a44bd40ff816a188407f81a707d2)) (q (ReplayFast.packedGroup 6 0x1546bb813f26ee4c2c01480270042010c6cf805700d635f429d876f29ba1d2c6b58037031a34da021c00526ee40249968d41006201546bb80431b2a034c0f3805b1b2e14e46ce406b8042009c0148d4100ae35f429d81e5035a53746b54057891a4abc03582d10d6e5242002cd9d1a9a010c6ca80051b2e0f1c0b1853900ae364c6ab817b1a7210d4b1b87d680af010c6ca80051b2e14e41e3804f0a96539425687bf0fda43fa002cd5702c6010c6ca80551aee15342a5854902fa05ec6a68d8f1b3a34e40b8825b007e02046c980af000a1cf407480f10e3200c46a040438086118c6cb40439aae0f5402a8d77009e15342a5813f11b203940ea8d4d00ae4ddc985932d0952008407480f71a8200c405e8d7d0a2622dc6cf8d750796010c06f8d390196020487740df8a9a16b444d8d92817b350401081d50a92151c06f8d9f03ee2e246b58d75059607fc1298259017a34e206fcd41004212a46a683d50a9615241e5814f1032206c3df87470ed60e749da81ad1b26366c6b5868508260e4a02bcd4d03aa04fc02a8d770a9a15240be817b1b1e34e4065825b1ab61cfc3bc87b9038a35d40f78fd31afa053c6cf40558a9a152402b83d501ce037c6be8d57027e2364214804b03aa367c6ba80551b2e053ca53881880ab542c0738143071e10a402581d503e6367c6ba80551ad5037e0fc82d280bb1aec1e58127029d015e6ab90b71afa15242a381fb1b2e0f5c26c83e500ba367c06f81f31aea35ac02a931f291205f40bd8d411b1e34e4165825f03fd0156019854900aa016c02b87c483f7038c09f90b71afa3654027854d0a920f1c1c1804b00f635d40ea81fb03e6010c6cf8d6b029e00cc40c87f70f9201843ba86bf019a071469b8d3904a6020c0bd80bc8707152c1ec83cd1b3e364c0a788190f7e53946ce42d387aa039c01c4135878a04d20d6c54d0a8e0b2c0d6414f8a92151c35d81e90796167a09ac54b0a8e126c1c1405d83da0f9202dc4c11b26011402780550782525a02ac54b0a9212a42608d9307820e72027cd5700aa01742a58d4d009e35f409d81370266365c6a08d4b265a52246ce816302f612a42608d391b26014e21c814e809f353409a8d41060a04c46a581391b2e03b402a8053009e016c2a6854b0a8e0b2404c8b7702c605f40bd8d8f1a72020438c871b0e7a1dc46ad8e6b035a094c6ba93df1ad504d602e854b0a9210143e081351a96522489a84a901320b4c1ce84c51b2504d6029804f00ba016c097854d0a96151c09a80ef1b2e4a1420187690ee61c5c3d3808100fe34e469b80d7276e0fec1c08d9107ae1db40db807a880b016c3b58d3b080715342a382c905b606b46b54349a08a05cc72843418cc63472184c33d271908663068525087905e600c895c816b02d41fd851d131202d422c83fb0c4e05e423d821882f30fec4539008816b261c22c80b5044205e480483092bd62622184c98f20120f8c301869d0612141420187a10ffe468c1a092970a890d064e091230f5a257424282b92be2267c24e897682f3088405a898707c6180c22c85d907f6189c23d900906822784184850508061ffc891895d0032272c4d2924713a257c44bb829b17561bbc6bd8b6f02f20ac21a0d00906821f344de89ca868340243ff89cb0bb2141c92389bd224627443e7895d0d6a20e41568ba48443261c22c822113de402416789cb0a0e0d044f089bd0f9a1ffca3e4341a012272c28383e30c06100c438834923cd088605a86270bfe40244c38221138a3b644f14221abd654944e6928d105d02d605a86e30a0a261c22c83fb0c4e11ec8048dab1b520d044cc82390a4a13d411088708683402437181aa816b11641fd862708f640244ca8121016a0d04090840521764a5c4b44405a012141c4b440b582424024313821f053a396c2e0965101690d0622383050cfe15048274297868213ca110c3e30c0617643e687d51042208c202926504420a5a2afc8af2049116622c8986868305f44aa42e5a7e6216c8758239847225dc1a494f684730b9418782390ac2257496b90f9130d08e63008d3304724622172c983067a0b944ca42cf984e14944dd4239866e0d0c4ae9155130508964ca81bb8bb60a7435381bb059e3a341a0855f12ed06ee2cd898f0d82164c35385db053a18048c281a50376244c8c488710f0a0894102898283771b042cc859b0b261a9c14e821f0c4e1bc44c789910c564614947867f03d6252c4268337141625dc0dd82390b191b0636089130d851b0614e86270de21c3400a821f0d820cd48fb867f20851b0e54489968d830afc10f86270de21c3430d8997151254ac505455f8d9e265c4c185db053a1a9c7468337124e176c14e86a70abe20cc405964d12f51af624c815d27c51ac60b1852322191aa6248802c8d3f0cf464040fb81f600b234dc2a904161cc2348c72f109226ba135c71104d511e623c8194818306240c280d7018119fe4ca82f912f519564be89652a9a26b2315c3270bff1c4c89c41c18caa2f64804867f0e161a4434d8a5908ca070463a85230a3e28fc0d989a483831a44804867f0e161a6c52c84ef07f6070445d869f08f6472c5e685231e22456c90289f7053a3dfa0e0c6910cfe1c2c34d8a590bb20fec1a882ad08ce1a945e985ff0b3218ac419917f03821f4a34fc69109de402434888bb031e) (q (ReplayFast.packedGroup 6 0x3ff2009cf49007e130483a84a9211241f41de801302c605ec0918e59019a397c3a180530e7a41bc1b3873511864fec7588e01131a411a009d089007e130483a907d08620ef402284a9027e48d45bb932d01ee0264758803100862aec00a80d3230641bc44f87c72ac6410c009813700c1010e8448f4920da3a6418e816f0b6a295c9f6844a807f04fc094931f1e9200fc700807f01e23ac478b80e92112058c0bd8e590192010a027d089085e10e463f9074808740244c5851f02a900fe06e813f0329004e82181db03ca07a40f080331ffa406c8458fed002641ba01bc21f0c3500ce82181e100663fb2014c0e509064edc700802f088241d484484b508860104077816902321d5401b9043005218ec00a803f019e41b451e85d50c7e422a014c42f088241d484484b501de05a408c87550f86227c837817f20da00fc325908b07820e641b38028807f0d7400a40378ada0ea4845801503ce28aa019d04303b607940f48ffd20360154845402987aa0e2a00bc3bf078a41d41b5906e8027066c2b1837703e6038c26c9085002e3ac4a5b80132086052c8b586d720da41d42c089431e923bfc2598167173e0c0a00bc4d9210a038c0f9814501e2323c2148eff1e9251a483a907d04ea09cc2598e59012a1d0a009c4d9210a04ec17983c501d20084014819b04ee0ddc0f98eb10a7652dc0f581bf043e08dc11485571c02004c83e801707f6192a00bc3850f661e9c39b874d012e041472c800724dd004e7008eb108023d240e193d4800b07cc1f24001802e00146a5803f1a8203ac0218d97006e01a43a880131b2200042a48033085e0e7c6c98d9d00ae1fec69b40338a9615340028d4b007e3504075803300821c643a380431b2e004c6c8800107aa1fd469b86bd00fa366c69c84132995010e6ab805d00b6364c0218d370026364400080051a96013c91584131a9a366c5cd8d9c80bb016c6c980431a6e00146a5803f1a8203ac01980410a9a152c2a4842f1b3a12d41d087c10e3201fc6a6405b80ba004c6c8836b008634dc0008d9d00ae4f5c25480051a964f041fd805b02d2353202ec0431a6e00040098d911b3a015c06780c92782355c6bb8d39081233dc6b2894480b700fc6a080051a9620d43a8873528e6353202bc0051a9600fc6a080eb00660004020842f088234e4064807d02e6016a021c0131b22000448b80250002004c7988d90807f00fc0a48d3d000100fe00080131b22365c0218d37007e366c6ae802900d5010e00080131b22105402b403f807e35ac021803f1ad635f402e806b9186355a02ec033002636440028d4b008215342a5802901d239bc6a68d9f00fe56240a740559cde00a42b2404385b634ea01fc0131b2200041ea803f03be07846bb8d7d01ce156201fc03f0a6a367201fc037009e00fc6cf83cb00ba35f402187f121fd010e01980131b2200041ea80051a960104027857f125a031c2ac8d76807f00cc00080131b2200146a580410a9a152c2a48d5701ca05147e98d4d1aea03bc03f959903ad00ce0098d91000200c46a080331ad600bc69b803f1b2e038420a854912020f540028d4b0ff602847ee8ebd1b2609742678d9f096635f435d893a807f03841ea8149014201ea000cd57002636440008d9707ae36540028d4b0082013c2a6854b029a353407780431a6e00bc068807f0e321c5c39980551a72035c03d81d5007e1c9c6a083bd28e658dc6c94055800a352c0778165015d00fe2a5854d000a352c6a680ef008634dc017804100fe1c643bb8d9501a2004c6c880011b2e0f5c027807103aa1c9c01f83c91b3d010e00093fb1b2d00060008017800a352c6a681691b3900060028d4b000203bc6a640019b2a355c02a8d41028a0f1c0098d91000a352c020804f00d634e406b803700d2005c3aa874f00021f0c0218d4d1b2601fc177892f1a6e075408994eb036e093c6bb4017828a004c6c880051a9601042a6854b00d21d443aa87190f8600cc01780431ad6005c69b406b9b2a355c02a8d41028a0f1c0098d91000a352c03580af006600bc6b58d3701ba00dc03487550016005e00b83cd1b2500de00280371a9502be06680131b2200146a58041009e15342a5871900b61d4421784330232364c25492ba80d702046a6405580aa367202dc54d0a962a0a02ac0051a9603ac1e384b10a7213b44a640438a961524259839c8027152c2a380130086365c1e28135070235041fd80551b2a100469b805787e2355a02ac0431b2e004c09a8d412236355a021c0431b2a0f6c1288d568087152c2a3801307860e042008d3727f6355a01fc54d0a9205240f881c71ae900de2588d9c802700d46a687b50e9e00146a58041009e15342a580ef0e2e020403f8d391a6e25040b18116800b355c0028b8d1a8100166ab8d4d027e00146c880350a9a152c076803702c605ec69c803f01021c5c38c87b50e7a04d46cb8013281e00741e88d951cbe364a009c0051b22152c01a8d571a9a03b401b817b1a7200fc2a680810e2e1ed409a8d9700261f1c2a484a9098224ac6c940379aae367409f80051b22013c2a49377095200dc3e087ef1256364c2608d97078a126c27485392476365201bcd571a9a03b40028d91006a15342a585470f6e04d46cb84c11b2601141dd87190702020403f83fb1a721c0c69b40059aae3534002932d1a82) (ReplayFast.packedGroup 6 0x2472020c01300620c340a480411f7a12fc26340418062004c00885671dce2b0402084b51ced01067e286eb0b0a3ed41e18425006a04cc07780411bbe20340688be105d200ec7ba8e7700962162019c2530502065c7ba40318022004c06b8145215d004600987bb008600c4009803f00663f2c02780111bbd013e0f79334806700c4021801300660b640f7908c806700c4021803f1dce2ea40f6827501b208f401989fc8023004c0188043002200fc560804b1dce03bc66a81b50e9e04cc02086511f8a036c02781ed04ea0ad2027c03f1751012e0f081e51ede22046e9403f807e004a021c0130dd6035c0a288d1009600c402182751271012e00986eb01ae00c40f780f322820b7c00382db1a7d010e81f8f6920d100c60098031007f051446b40318062004c01987bb1dcd00ce08a81848063004c01886eb05b22b041708f6f03c23dd41648011265a335477380ef036a4f743ab888d0efa1dc40eb8d6f03ba15cc2ab87971fa900c60098031226a0c1466a800710ea2b02018c0330025004684d80131a6a004401982c905c20b647f888d31e2641740f080d701de059c0da93dd1fd61d5c3be87710062220c802889d27360774129821f05664362019c14501ae2342018c027118500a627e80178cf624fa009cdbb031e36ec06b8e1d0026423c1f3817f1d6e2c8c8048539032a0edc6a88f570dee0d7420f891101760e9a009ce1d1b762e3c00b80d702ae423c1f38dc7006200a40b1817f000e2c8c16484b11156126c70683cd076e2e840098f5708820e9a018c01702ae383c6dd80d71c3a423c1f394e70ea21d1c014817f000e2c8c1648a8f1c1a402429c8195076e35447ab80130c8a193415b83a68053063c6dd40179b76035c6e68e7b0052062c0bd8ed7002e423c1f340299cf637346dd813f029a3b5c1f3818f002f04e407e808f1b76035c211815702c605fc0038d4719862c8c164875709621e64455801702961bdc94b835d0602235479981e11e5e3cb411a80d8802f03f404781951b75004e6f68e0706ba37d2002cfa70026005c72c80cb2036032470080cd20fa01640638043210a001477f80111d6203ac0989089229a274c03487590fe600a4843912f046e412c01f925b115500a629a8b7c802f004c02c80c7008642140028eff00223ac40758017010625049db8f4902c642248a680690ea21d1c9da90870832523c83e94b70a72469a00bc043000a3bfc0088eb1026238048a6818f02c63d2478b81cc8027010c8429009002e004c83e4017805239648048043210a001477f80111d6203ac0988017006241d4844914d13a614d40348fa7210e1d443aa875901ca00fc42187470fe626044558e0100a613ac16488e105f6001c8a09042806300a472c8043210a001477f80111d620efc33b9088802f00a472c8043210a001477f80111d6210bc00b803120ea12cc4e990e0806310bc0148e592012010c84280051dfe004475880eb079e42248a689d30a6a01a484387550e824f6c2668e00802f00a48048043210a004475880051dfe136c26f801713a62602014d00900864214844853920fa015401483b9077e013c061402980aa010c8429009211214e483e80db0a6a421c7d38005229a3bfc0088eb1026200c40208029296e0f542098d5d0066030ca4383670e3a10bc6d690748053010c8429009211214e483e80550a6a421c7d38005229a3bfc0088eb10262015c217844120ea012c44f906f07aa104c0148f488097010c002914d210a3bfc0088eb101d61f1c3ac804a80af004475880051dfe4f1c7a48f1702d2260202ac043210a4024844853920fa036c7d38005229a3bfc0088eb101d604c4018804102c601a43a887550e8e014c2bf803320de52dc5478b91020900ce1ea803280a7010c84280051dfe004475880eb0262137c00b810480670754019814b00f5012e034804b2111005e0219085000a3bfc0088eb101d604c402f83c7078a0f2c00b907d20de422c7d3856d2086046c3ab87510f321d1c029925b085a139418040539ce637942098816809705a47a440439f4e43f402580051dfe0044758804307ae0f4483a8053106a12d48444053a0de41f40028eff0eaa1f0c9cc908880170ef4005404b87b6010e27b814d1f4d00467d380111f4e010c7a480c701ae39640259085000a3bfc0b280ef2112453421a8e4700d1012e02180731aa5010e6a18fa6802714e48444011a23641f2002cfa7000a4214008907d00264222008c011000a42140728f49009617a40b1817b0246396446180811d6200fc09c80ed00863c5c00389c326a244ba027c44120e9012e8b48011a6ee3d2400290852112058c0bd8e59010252247588011002641f4072803f00963c5c0038419225e02649a7851c80973ac40769085027202040b180438eb6041201fd4b70c8a0f542098d8108fa521c22940138a724022008cf491d6203b484388010eb64ed2002c13f007e004c00281232475001600983db11b23d2401f84c3098212a409f9089024a05ec0be8e5920da013c00288c31d61001672c808102c603941ed907501fa001400a825b019602ac008873f07821d24845856d07be07dc82180071b1a3fb2002d07503f21364711804b000a163c8458ffd24b615d2008c0311cb202040ea8045015a014c39f80110e5604dc82181fd03f207bc845809f0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee17c8ad8836f066c4ae41b5a8ea1ca20d1c7e311e9066e0da850f0a161414a148bde82c305840cd81a3036a141493f8cbd0e261134a778ecf08ea4c620dac18f05920be418281ad85323e620d1c161146d066e4cc816185f20584294965282c316ec0d182f912ba0b240c7821f033605841828f991f2a0a6437184af0f022b020b0c18f02c1068e2dd82f90592068c4fb85f912ba129457e819b041627c44ee8a390aee28ea0d1c5bb05f20b240c784a5166225744f98215033623ec2f589f913ba143c68189fa8337001c0c790090e2617740028f99222a296464e8ccb090604847704197a0b2417424c8ea6831b053405a8fe08317272405a8bde82e30cb41a9869b05520e420b3c7bb0745056e003899882ab0434170829e829f0ac42d0414d816a26b20a4c4951311050e19e8343142500860138021032104e671684770bd60cba09bce091c0614e470241359d6a3acc29c8eb88267070457e4131800e19fa094d3090345049e59e829315a1049671b816d1f29048e0b4816d1c55047e15f8608823719a40c1895c8233290c8a241158c4e344a089cecb0c46418204dc6ff01361c4a07bc6c910d103ce287850b17bd03c630e83f315e225240c840eb844226e201ecaf1007a0642070c9d52011037e61f89931816310c285932917f5036628f8be081a7099462f402d87f200b205cc52115c902ce13e8502809f0024516898f0166038461940099842013c61a80b3186630c44c780eb001230545468be51a065982027c0b31866002460a804f28ea30ba059c0b9001230540278c2f016630d430a930f2be230c40698b08816730840048c15091202e44c7800701662f44adc880f271e2c24352865e8167263c06f8aa90a221bc405c86cd001230540278c2f18621c3c44880d9161202cc154827e81bf087c18786f10d9a0ccc06440b9945a037c5e88c21017230d4189898e8173037c5e88009182a013c6178615261e30c419b80f1155202e44718b6881e3037c0278c2f001230545168c2106f617bc10589f113ba2f942c38bf681bf28b461086cd001230540278c2f180e14249c8885b10ca43ac39080f1186a275c06f8b0914d22f92078c6b50d460fa450d40df801230549839660801330840048c3301be30d44438c0681bf037c0048c331842263c61880e78a224b3442e936a81bf3084291851f145a02c45fb40099842037c5168523009e30bc0048c350e16471a06fc04f185e002461a870b186230840588bf70a3e037c282898f0bba4b34962880515521c8c8e2833706a244845844009809e30bc2f58c07131e30c4610804f185e002499492f917ee0cf43328bd081bf308461884dd0952016c5b4830505f20822027cc2101ce30d40798c3301e22c2407b8a2d009e2fdc22f80df131e001c04c832b271e2f4419c87b10bb251645f240df81ce30d40798c3301e203dc0278bf708be28b458486051552480441887cb131e44a406f8be481e303cc61980f1145a03de070898e81e3039c61a8c3101620ab4af88bf70d66305427784dd0a3e03c2079c0e7186a06ac3138a7a81e330c43138c2d0b4a166486940e79842263c07390eb2c8a30540788337067a11c45e840f1ac8a3054ab485252cc1039e37880e70a22143c0788c3281cf216c37894271866039c51684f501e3182c5f240eb800e1414288850f18662f9422380df1551039e42d882f0ff21ea400380990c02509c61980e717a2251c19e8aa92b4a17e41958b0928b2082c5f289dd28fa2fda073c099064e51649c78de72a322f92070c163031e308461880e1182a13bc29184dd1f9903860b1818f1862308487c8bf7180e149c94b850b1bc230d4a3a8a8d185e11ec6468fc681bf308428d8a8d182a037c61a80b117ee30c460384ef0a3e137417140df800e17dc28d8bbd17a22a3460a86af0992080c6178b090426127a06ccc350d4e0cdc366898f151230bc06c835517a2037c435860d17ee47eca9d40df8a2e301a06cc00706962c249c7865e81a70cdc344834f01622f445fb898f0cba2f941f68c072c42145c432872121ee402460a84e30a3e14fa068ce8f0a723a2a066c6350c7a174a065c0dd152103263878004818f0ccc00240c39226266205dc86110de4b2205bc0bb016e087205ec8ab17222602057c217149a0a0c14540ad800e063a055c15b02b2370a050ce3302e63b5a04fd0590ef6417a04ac24313be30fa047c6fd000901f61a48ef280f3095c199407385623e0a035d3830471018e182905680c30ac402e801480bf26b44d58965037626c202ec97704c2099a02dc0990dd2170c27f4059823e429c1dd90b480af0a9c13140558c6e1032029c68b197d013e058820080970efc2d74043872e0f4a020c48f1dc100fe1d28a3480674b842074031813224fc2bd402f824a2e2c09540118022004ea1493b68023004401f8f268023004c01886eb20923cf40188ac100823f2c09d80130022159c77380ef0dd639dc7dc804b096204647e28755006640246ef802f00863ef4029805500f20f74680804e80ab036ca14848280870f3c02140338ace132c1e7844109523f2c09d80c302c6001c0c082e11dce132c2458f6f01de04642b987570efa00cc0eb80631ee9014e09d8c8b1bbe1934323802f009f3f545028a3c80973b9c73b8fb91741010600981491a7a0102021c08d0c4a) (ReplayFast.packedGroup 6 0x63c0368fa32012006c2928a2480db0a8c804810d020e2574036850f144501b61948327031e006c03680bf0912209c8b485030dc6172453e410d820e0c9c50f80631501041e51b818f201200f4083852506ae3eb2083c01b144902fe29791d080db170c37384fe807b00f4242803d00da2ce40b8406d80da02fc0b840f188f613bc02040bf831e0cdc05f895509dd02fe01e90090036445c23d8040816f1ca47e1406d890a00f603680b7007a0cdc0b880bf0dc64854089862320c902fe804801b222a3a6423d84ef031e3b8205bc33700da05c438591c480db0cdc25e403d866e12f42e4833702e21c1c98786e30e163c440c785972011006e98690f909de402403686e50dc61b9c00d818f021a146c1f991051dc219ec01e85d30c2e254454c8e650b8d00f6770842b274200f41ac8b191f5d00f61f9803c80db006c08680b7172e43e4277806d0f76006c0c7810d06ae24343948f9e816f01b42d5811080db03c403680b707e64c3400d818f021a121405f915b06b62c647cd40bfa25e1e4205bd009003625740c790f90bea49644c5406d803640240c780408037006c05f811b058d006e05f82c7021a006c03680b7261a04340838d7121f213bc2fa8f9e820f01b405b90f9020d02de986810d017e0b1c04c851b07e635442e081490c4e17ac30b83fd0586174c0ca83b7028a0bb40ce81bd016e5364a43856921f20b1c04c837282931c4c53591d300c101b69869009021a146c1f981c300da1c4c0a485c127f229acb2891d3002a2a540df88f121f2015a0a4c10d00da1c4c0e1930d2012146c0788ee11fa244bc6f190f911cd03c687c84ee80db070c1f985eb0c2e0ff42e9806d261a402405f82c7021a0fcc87b9105005611b4277867b092220540788a470292078c371816701ed03c6044866b10ae0f3c227406d87e617ac30b85d303864c348ce83fd017e0b1c28d90f901e213bc5ad910508da19ec5f1806d004602240cf85c111860edc319419f89de40240c187bb1e3a03da036cb5b2012291c10e814903c6067c3718591008203dc0368aec838702fc163810d0037006c2e2410d816204320d1c5f5036615ba086d0f909de402405f842f031e04345208fcd060a3e440d1852310e9046e1938484821b063c87c84ef20121884015810d0e16471413c8ee125a623e423983b2821b4c3428d86210386382c04c818f201243e41f981c50dbe1b8c2e9910508da19ec24881e3033a0644044844f12a22a640868f1d0235071627781ab0ade3f420e1c621261a146c1f985f906560fd49f0819082e33b2c19d8b988293230c1db88a882031c4c02d40bf87e602fc2f586170ba610ac08041438042162a080c1490202063c03182c906ae309c0a183051f5a3e2c8598529256505261f980bf0bd6185c2e9810105921c2c99592d307122ce413c842b0fca05c205fc0bf00c630fa080c0bf00c630fc1648007020225dc03185eb016219940a489a50576248487c8d328293018c4f7410185920fcc8ad915f065a02c4003900900c643e44c585f509de27bc2909080817f0b241f98627020202fc00390090386456c8af832d038a445c87c829d159205244c541c5ab26592c1e783f322b60cb488b94cf240a3dea0e1c101059202fc003862712ee070c4cc823910da1e746d7898283870fcc242832909fe1b8c030414992ea0a544b440bf8202189c0318713017e28ca083c5f505e902fe0318c27031e0b244ed80bf1aaa3a42080c063059243e431084ef201206ac0808149031e28cc05f81c108ba01040e18305020e08aa0e1d00900c6102c2918c6b1f463a74194841a838340242fa925913a1052600380191349040605882bb061e40240d590f909de018c16483f3031e28cc22e80bf122a0524080915b12ee2cfc2058b4882030b24196897102022b4a0dfc2b10ec21c4c00a4143837e050c50f833b16fd06fe03183468377547438741b793e20d442338af6835b1a5494088650e42448c5fe419b8f3a1c7c24e86610da5064e058944318362ff428f81931fb24b4c0be941f1aa20ed418c4193a886306c0588bfd0a3e0ce484e418d853a1804232822d0a1e16f443b4149832649242df40638336052400c82f902b60b240cd8007201206344c584ef09ba06b44ce851f00c506b60cd80b1029106360d6815b0592066c00389a302920634058899c831b57c457e8007085e2a340c641ad836e0be41648149201213740d641b78336052438594430592001c4c541ad8e16510c182820882b706b40ad819b02924a5c17c82bb0d960b24003868f2bd225dcaf884ef13161aac24381b682b7066c0a482c9000e056c94b82f905761b2c164868f09521aac24384ef036f1a441828d84835b0b240cd80071311056e4c594751325052680482c90336001c0a4899903360b24003815b151a15848b490f912ee121437193592a9a19544b48ed912cd056e353819b0592001c7a990f1109243aca7b915f12ed052680482c90336001c0ad81491ea629e44c1414982b64024164819b000e2a340a4899f13363b6487c899c82930b24003814882b70b240ad819ba01205860cd81b702c206b43138a8d21f211ec49b80b528ce149c4d341ad85f213bc0cd82c9031e0c147a98f9082c3524c17c81610a0a063c0d6416182c206ec38582f90336063c4e48f93252e4d1c7c88a8d09dd)) (q (ReplayFast.packedGroup 6 0x14140218041003e00343788027003a006c8048a8d1dd61414021804101220c3c04a833d17ee21141be869717f20d5435b844520c5025600d8bfc8123006c0069009004e2a34378801d1dd6141402180618a4a11fa021cbdf17d64ca45ee401d951a009c804800d00360074195804117be2fac4c2826917b9010604c833d00822a8487b846d07c22fd43038bf880831494306869f08ae2a8c2838308803b00f45468027001a0cf4804830f0bd6006c003897b065a018c15d8beb13960b3c4dd86810a0e101c306845707c625dc3e687d5043210ec2ef861913420aa410580a7072a2784144869d05e20072013c0270082046c4bd8063007a17ac6a48977001a006c16789ff10de1fac021897b00c6003400d82cf22d2121433f83052c4d010e08d897b00c6272c00d89bb001a0b3c80485f513a222cc0af89ad13ce146c1f6826d0aa101064c180278bd6402401e80070132010428d83ed24ea111c5de849f2962008c0138213020e04843c086470362010a020c01b00822f24020806110e61c84804800d178e01c6287947c80c3006c01e800d159640245e4852525861be44ff8337034e2bf2020c03d0236001a006d009008200344cc401d8ad615c42d19546801b006c006801d048a354428d9117222a402c36e8c70803b003400d8061222a11ec74a9475003a262c2fa9415130d0186006803d0032006c385847b1e22362c579851b222e13ec07f867b055a25dc02e829b0656268c61f815b12f500360068111007a006c090818b00c2018c94b82c7013201c44dc82c313561eb44c584ef116101c605a898480c3053461f400d801a25ec0318994801b00f4078800d258a5064030400da7f217046a8803d01e2026400d80712ca2003404886e3093e52c416087ad13160ebc903835102fa01742af4091807a17046a88091012a580c16a4095828a1eec53640718b8200f4078809900360caca2c80e100e2024637e9315006101c61958467075a068404a907a808300f40038099012201046a885c127f2034c03880f101ee00342fc832b28b203649f0810b27fa0a940a282f6821709344d48211032100362e08d51007a006c1519651021600341a895f116d6119c65283b502f6481c37185548217042c28286e3202e06a2085c11d205a14dc81740f7807a006c5bd92c52832594407b40f18e16334c07840d39aa2006c122900b0e162dea038c041007a0a5c020803d00e2034c38580f1827250641b240d3807a01c415180d30ade03cc8d240d3836603cc8d294131c3e33e2038c0410b82354401e8007013217e41958cd328b203649f08071000241dc0d1856f19f20f8c2ec86ef20723e149a183f907ee0c5498a82a5021614ea038c03d000e111c28292c501320caca2c8cd30032006c06980f100e231ca078c51f217a135c854407198ea2f8445d81332c024772020c03d000e01c41958099021a010447184ee80e301c422a811101e2048628d8a8d0b2d04463859475170903de006801481e301c400d803d01e6115402084ef0aba57c40068b4b10120052038c0f1054600f400d847b0bd61c2c30a941900e2193c2f04071803611ec385803d25a651d474a801d0bd6001c04c810d07ba2be403885a902aa03da086c01b28b222f423d40f1807a001c01e8f9d008213bc0908489151a57c4a3a86b52bae29bc15882231559036601e80070132516406e83f1076e15ea048c03d000e006c078821f01b22a34aeb8cbd17de3004048845722521f443b2938101fa45a4236810d0dc604441228e128223376c26880f6821b182487440d981e2087c01e80070132006c2778ecf021a51647cf9379210237ec04880d9192d043600d8c011d9e13bc1518cbd021a1b8c17a84ef1d9e0a8c078821f00364de41228bef0122115c708410d803652c47e58d51048a00441d7828e820f17dca45847911862b0c0a588a881e300f4003801b01e2146c546844709de3b3c56b8acd15c2142c28f90cc81e32fbc65e803d000e006c08d8ab3180230442e28c4708ae4b1419585f901324a5c2a287ff0ffa1f344de804f03424894a8286490c8e0bcc1aa901080db26ec5f5841113dd00f60789169007a063c8e78fa2807b03c4804818f00da006c2938529007a26ec6718a8d28ea324c61f847b0f7a143c1b881aa807b01b480485290a4e03c40c7803d0036018c4bf8b9d151a51d45c0847b0a02143c1b88fc881e3402401e806d003603c429185271726018c66740f1831e00f403680f112f6018c27781c081e300f40c78fa300da1774371813c807b00f447182a3020e063c804801b01e100f608d810706ae063c01e93d2820f01b401e801b020e1c2c0c79009021a046c1ab410d9f5a187c2938cc9137e142c41e41078bd601b400d8b7b258a19640c79009020e1854a3a87e5238a09e427780411d2a04ac6dc891f11ce17d2083c06d13b600f400d8c0106ae149c84e40bf88ea14b205bc4f909a901b605f806d020e238c05b9429016e063c804801b08f6165a05bc18f0036146c23d81cf09de02da05fc95d031e02fc03690090036285c5b78107143a06ac22f810d151a11ec50a850f06e1043650c84ef0719041e0c7806d0e1606d4a3a82f4817f018c519406da012006c4ae806d017e296c5408161143e0264a2c86ed1496141422b8a65252e15143ff87cd140226f400f8a76817f) (ReplayFast.packedGroup 6 0x23a0d9c6190bde082c41b87950d3506a643c801c823b00440d48dba8177047465a82e7017500d601a8e1c836303fc57a41a982c64cb472041a18e2606840bd84bd08560ac437f83ab109e01740d3cae70f1a32b20d1c35714920d6a0d0c0df04a9067e76f8fa2808f1aa4023400d801a06ea08cc00d023101e6006807881930034064419d801a09aa0c6c00d094d062e006953482f7003459d4167801a08fa0b0c00d0b110576006851882b700348a94155801a1e6a0a6c00d13850526006953a827b00347744139801a4512099c00d1dd904ae0068cba8253003464d4121801a2d0208ec00d19bd046e0068fe8822f00347bc4111801a091a086c00d1b05042e0068cfa820f00345ca4105801a228a080c00d063d03fe0068a9281ef003466c40f1801a1c3a075c00d0e290386006871081bf003419940d9801a3072069c00d12e5031e00689968177003469740ab801a2c42053c00d189102760068b54812b00346204091801a1472042c00d066101c631c8730807f003401f406d893e13f45bc84ff0d0657e42e88128801712cc005406387920f2c6864061801a40244cb850d1309017e006809d047602147bc402d86ea12440164029813200a202dd00900a6016c9c888610fbe21ec4ca405b80a64e44119886080a72d8c0298b65001a2dbc5b888ad12f60b1cb108a1110ca1c843084053801a2dbc163900916c62dc42848a11252e1e94977852721f22d82020c477010a2ba2007c00d1469002e005800f052100f60068334806b02ac73f815d1ba1009e553801f801a2ac4013805312c6144400f8aad0c2a00d44338723261e2abc19b95cf11c62a5a00fc02700a643e400f4027801a2ac4013800d1566010401e8a9d156200d442d90eb22560b1201ec03d154a2acc29290f91541010601e8aa509122acc0208525220a2a82020c00d007a2a942448ab315624414238916915420cdc2828041239100f6254803d12c5014e0068053155a2ac416e801e80a72abc0068aa51562014c54f850d0ce24c8c550886501621c844fa85232599014e0068aa509ba1aac55884b900a62a84058846f112e3d9455185930a121ae2029c00d154a2ac428f80e712c500f60068ab315622a94288803d15424664020c86d0e3e00d201ecab3154a2a8c00683f31562144429086af0d26112426b92cb01762ab429e87eb0c2e11549589132806b1b549b58aae803f2a8400f800d12c600d40b18ab10bae505c4328721007a57ec8d18aae807b0034558801906c62a7201ac00d1562009e2888962803f0034550845f156227d400f88650e42257c4b1401f801a2ac44b18511284d007600680c6803703b43a28104801b00f400686f1003a009c003801f0b8a006a00fc03d004e001c00e800d0de2040200dc01b2012007401a8027007a007c54680070236016c23d800d00a61b8c01d90c91f92124c86085250b824c541d68bdd20a6432c020818d0d762ae202dc45f08ca2f72029c01d001a1bc4021c7130009007e01e8027000e046c0298027006a007c804800d0036010c2fb851b179a18042648ac70a4a117c184850b159d010e0298027001a00d43009009003e007400d8be1194a143c0218e1f0a4a0c2455a4053807a009c003800d006a1804804801f003a006c22385050a3632949c785b306122f32013c01f004e262a021d19118b5009e804800d006a0074378801b151a11ec49b80270a4a27a201ac01d20120034378801b01bd009e00e800d0de2006c07589a6803f007c00e800d0de21c4c80485210952006c27788a521a9007e00e800d0de21c4c8048521095200f400f92c5000e13bc2fa90d4803f007400686f10e26006c151847b201214848cc88730e424a9400e82a3001a1bc438990090a4212a401e805f000e016c67c85050a7d0076013800d067a402401e8163003a007c164804300c21a9c346929700c6262c290848726ba0e1c350886f10e60bfc17e87df0fd6202c39091ab226612ec9ba83c11afe128c283803506d21b4415e81170ea21d543db87c30afe0e04029854308c20e6a031c01d003600340218061252e40242858de1004e0cf497c8bf280c3010c006801f003a009c19e90090036018c22385050a362fac97c8061199d018e021800d003a009c19e90090036018c282851b17d64be4667869f15b9018e4ca800d008600742778027067a402400d850b25f2333c56e85250d3e43341518cf880870034013833d2012018c29291c910e61c8402189cb00e2179a021c027001a0cf480480630a4a47244398721003a010c2fa84dd00e20a8c5f04043803e007403680911316111c02189688123018c804800d0a0a146c4928bde808701b4013800d067a40240318525239221b43ce886f10161fac306801d2a5e006c102869f0b620c445ef84690cda146c2c984b722320e5402191a880db009c006833d2012018c29291c910e61c8400f801d09de17ac00d80711bc2150c5ef850508aa111c46e8db707de42c2031c00d003a009c19e9009003622944d98cc5198214849ae88730e42109c2f3401f807a001c00e8027001a007c01e800712f6018c4e5401f803e018c16340438cf652b200fc33d16de255c4c5401d804e003419e90090de200f400d8a8d003a001c4bd806317d6272c167850700d9007600d809117e2009c00d800d0de24024546801d1dd6))) (q (q (ReplayFast.packedGroup 6 0x3f6026938f01f90276192809d01fb03ac0d8409d80ce0cdc4bb83252856219c3919573004d023e00c809d029212f4047834d013a019c23d8a6701d6063c7e4409da3b2515404e9009011e019c2eb8019023a13bc08580fd140e148c07f89d908be2c9a085c09d2012023c03385d70032047450480ff15d60dbc59440ffa012006400f806701fe06aa07ec09d0d260474033942710ca1c8443087df2012023c00c89770356063c3088ec709ae173c5128fcb0a8a03f431091a108aa068207fc6211b66468408580578dfe25b402b409d811e027403380ff12da044437f81aa81ff00640c7800f056203fc02b8f7a823b03ac8f6808f12ee04848b9809c81e703cc0944111803e0412085c18f05623dec033829d004d034e804817901a5023e07580192012023c8db810b09de063c7328b751dc1042e0338605001e28cc512868908be0c1a084c1af1fbd02f6129814e817305b4396409582c602f2033cc0b1462042404a8d29021606340aa80b917f651540338c188173063404a8693012a2fec58680b917d1042e0848c43012a34a428486930da6216c89590eb067a0b1499985212551042652c926714b2042404a8d290032041c9788c72821329645ea80951a52142434986d310b643ac43087df0212457c5184109964a042450689ff14fd0426083810922aa0cdc9a48b0c8213025469485090d26348c0ce85cf271e27b2081d155001103460688e8880f705049cb8305276207d403d40d9821a058c248810701b204b448640d982c602441f68a51012217ec06f40c38f220022052c57f02121d2c08180a4817f02fc52740b98bc606642ad40b5846a0bb2057c339046101ce03990088153037c407803c80af015c01e40a1800e0022049c03d0009023e00f910a80df063c7eb406d89fa19ec0a582ad103a50c49d8806c80c3295409180a080af40240838163031e015c277813302723c947e6849102d204b47724057811e01840838163031e4e3c28881390cf6015c0b1809100de047202bc4bd066e10ac15f938f0132058c049936104ae0ac45a88edb01b2595402b409381262b8467893550d262d3459a88fb1a45024e29192f11fb22b5c070935511f62d0a047c16300e7063c035c6f101e2276a030d38f2012018406380270a520d044ca4061818e0afc0309361133101868048163031e4e3c4bb80610216142428688e312d227045ef82930a46095c0394061a0124e3c9aa897512d2238cb2a896a80bb148451440478bde050c19740098012031a017c60f011e21ac42d865b0da50026804802f00122652017c05d00d6264c05482a9041618542f7821f130602d44ae818f015e02644e78adf008e01843f2800506da005441b81671bc6262c2ea8e95019e148c978802f012502d602e806b132606dc054c06b132602a41a9815e80d701ac31380eb035501ae2eb805d13060d8c4bb80b9016a0cf4544806b0a1a2faa05ac9b1022202d49ab83f30a9e21844f1880b21f2262c18589ee8173260c1b1897701720fb42eb90e50a0a01ac4cc40b99306017431380e113ca262c0a380b9018642720a3d4db0aa60fb431380e1000a175c19b826f002a26642248687138e211c4d9404780c203ac02380a906a5011e02e80eb0bde018437e898306a227ac15489a112ba063c01583f9015e026423580470f5a544c48287a2815f25ec33f81d080c3017403080eb0bde18540af82a9134227c414380af07ee051c57b81c9010a1acc0234061a50e057c0d58992801301744c180c901e2030c042899915121a9c4c9800902f601844bb860f2cce2622030c5ef041623ec0d4883713ba4a62004c0f106aa0d5c10581b311f606a40d281b900c2164cb1480088153041c058898b02be064c37e898312ee18544ca89870a3e2624284862d064202a20c9c9771306510c0588193131613744c3851f2cb505ee0c78fae82bf18544c1897706724c3c4c5815f12ba063c2918fac82bf1854987898b1306119c0548509131102a60cd87e9132a02c44c3899109ba147c0af898880bb06ec054805d0c2a06f40da405d837602a406f898302f625dc02e82b1201d06ee06f80c88153037c064833701be260c0de8977004e26540548293168a25ea0dac98301be40240dd898312ee0ce406f80b1261e06d44c541bd82f6037c4c19009066e0d444ae818f1f461ac4293898b004e26544c38689164244244bd8505041a0ae472a417b81be260c0bd81bb92ba063c953417bab4202c40bd41b5a0d6147c4c3417ba012262c06f8995130e137428f84ef210105e62848968815325dc19c8961018e009c4ca85e50526369c34480a905720d7a093c09109fd039e31380eb0009023e10383450c1e1bd2006c0e70e0e0034514800f011e4022073c70720120034514851f1449018e0fe931480970aac031804b217d036649e8126803f402400f80d901ce05ec0bc8019003e0364073817b031e003c7e8851101d63f2c12b809082f7058c291931681cf007c26e84d71819036635a84ee811f25740738a32803f402435a80d90d6a023c47a83050cfa007c107898b000e063c7cc86fd0645007e35a801f003228a200fc6b5011e466c0bd801f12362c120bdc67d063600f4047c6b5183603644c586890a221b4c4318785011e009c0da8be104ae03ac0bd8037183106d635a95d523b22c12047d2e3064a) (ReplayFast.packedGroup 6 0x46c09b4069a2aa007c2368009005e062406b8e21076e020c88782ed035e064202ec0691ea24264017805d0002062406b807302b2350c75c4073897a0022034d169240e01a4a14930d017603dc0398be10a1a0b9a039c5210a5626da034c05d000206240088103000101760b18056807f3d6401f801480b7006c049405780b6140c24485b9031e00047328069090a016c0c78001005e049c02b805c80d3016c0c780010cd213fc06c819e80bb40040d1405b80b6063c02e83f30b92170c0158001005e19a44a08f97018a0a040cf816100d24d84078406987f217442e1801f01be092ca8982e1005a03ea02ec05b1cca000202dc05b01f204e202dc1070259006e02d801b22a9016e00d938f060a014c02d800100ba01a477981691e7101a60298305000205bc0ba8ed280bb083c02d938f00a60c1400d805d00022e3c034816f1e3501a6107805b271e014c182801b00ba2e3c7c5405d800201740348f8b02ee38da034d6332615017603e817702ea389a00dd38f060a014c00d913500ba0004034828d1b8901a602e8001271e006c89a830500a6063caa9405da71e006c89a830500a6016c1878163000e0064039805d028a043c07480f11e7e394c77b808102a61d743af87530e8202e482994d320b212c4034405d80e64e3c3b1801b80ba006c039c17f00324e3c182805301e23e62037c08b087e534200dc05d00de016c9c7830500a6087c00c8163061e03c479f8ea71ca603b404081530ebe1d0439c80b907fe414c6fb8f9902fa35442e084e71fca13340cb801a80bb4e3c18280530002063c02e938f060a014c107818f1f3203ac078809b021606cc8ec83f3018901be9c7830500a6001c0c780011d06250402ec1251e35016e02d805d00cf0064078405da71e0c14029905e80b7063c9c7830500a63e52027ce3f1ee609647bf4049811e002201bc0cf1bc500be48681850001007e042802f003e00da01fca5f015500de7d1802f815a002200fc0090142000476f8e39226a25043c8400f8002003c00f802f200200dc05e8042806f02f457e402f800203ac1a5801c803f003c18790010039003e0478072801b0e545298f0f063100060008a11006e003400f8a33001e257408283372012169c8df95ce801b000418290b301e22b62000c001144200bc007895d007e0034804818f01e2012201fc02f12ba0afc04c815d031e00fc3d684ef0e523f2a01fc02f12ba0574078806e805f041c017403780022882017c001144200dc0178325019100de0068090805f003c28280270daa219c391802f200255cc01b8337042a0402017c18f01e23f6405f81550121003604781b0800300bc02d830f001e284415d800102e228dc2ce88530cdd00060178a11001e0004514800d023a044c19b887d0f56014c1b0400d861e000451486b501d61c12000c02f1422003c00093f310c2202c01f4001805e2844007811d0002003419b887d109600fe80490f3146500060178a110002009c0078a33015e280c105816c805f00bc01f88e3145100fe804800f00b60004013802f007e1b4c43087df144e0c3c25484d708b60ddc981804f21c6288c4f5818f20c20d4c2778fa8805f016c0008027061e003c0b88a37020e28a4357960f021600bc01fc03f12b900be007802f10d6280c306820b00cd016e00786930d12298a000c001146e003c804833d00b6196c33086e110b62cdc4ae405b801e0cf43f3886d059a2894968885b225643e402e82c48003289c10f830f01be28cc0078001201200149c8886110161f7c284869300b61b1c94b80eb023a062c5718337035a210424381aa835b003c804805b0d2614249c888610fbe202c94b818b15c60cdc00280eb023a1aac0d5c1131451062e33682b90cce1282089d41d0019016e508800f2202216c8959433066e0c3c0078113144e0034a0e805b145101ce075801c80cf27745124053826221d403984970316014c19b833f0de63704ad0965511e9014e43a81b50d5a062c039849700a6023c0338dc10a12149c9c8857d10ca1c840d5853f09c22faa029c875036a01cc24b818b00a60be45eb805b057623d457186b5004e3704082850906a606b44f58bea836b125c0c5805b21f223d2039c13110ea01cc9594067811e0472026c04d00cd023e313808e8347068c0334047808e019a038c07100cd02f631380bc80830104033407980f2019a066c0cd00cd06ce1978066816702cc03341b184ae019a0d5c22700cd06a631383ac834b0f4c03341a1926a019a0cec3b100cd066e23b8066811b189c04640338066019a0ccc6270a29064e3298066831b189c788417b9c5a019a0bcca4500cd05b656f806680ab015403341679666019a0afc9f100cd05561c48066829f273c03341499342019a0a3c95300cd050e93080668283200c03340eb8c4e03aa099c64300cd04a63208066824718dc03341218c32019a08ec61500cd04463098066821717bc03340ff8bda019a07ec6270901038615480668157195c033409d878e0f2c865404d8c2e0382021c04300322c4a021d157161e013401380ab0d4e1a249fa85fd00860274070c2270291027605586a70d124fd43068b00809b25dc9c780068087010c2388043009a023c07e809d03390136971804c813b0134047804300ce4b8c4bb90090c5e038401b8a8a8087023c026809d0085)) (q (ReplayFast.packedGroup 6 0x2c02b801901e200d2010c01f01be085410d8013001a0084014402b8c620aba014c0df0006015c0ca83650032024409f8d7102860302010c0130006038c072819b00ce015a00fc0570026003400580070c1219f42e587090191007606e92e0802700340058013003a1e446db818700ad007600985cb0006037c10d801d0146106c03c80f10081007600580570032006e07888688027003400285d10006003e00d8149005a0542006c003005a002c078805b001a003c7d3811f0039003e2e8800300360082006c31706aa082c06f400580720014006800b000602440b3816a801b002c7f7909a8017015c02780070026003c08c85952912060c804802b000600b4078802729323f44006800a802705148b6911b000e0264001802d0026005e078817a8027005c281400f801e353c00791692912015c00981828023000c016400f800600b400780f11a69003e007800322360692007c0570022003c57640118052001a007c0f30021000e0239009000600bc00380992002007c0c684ff21ee024428184192a1619ec49f8d6711723b3c290800b80a6300a001c00f005e001c800801f003a580c001916d028a11b40304003803e4fe4017801f006e05fc007835520020074022800302fa00546a896032012058c04f800b0076029c15085d7282e218c410803f0b2606a4ade914b0b0600c201fc01503ca00fc0328f09013a18a409d84b101de432c94886bb12b10116ac9802e801740048648f151ce243548038ff70016066485c403b8a4214941bc8bf2806f400400a801f2c06003c00e9009006e054401d835d013d00ee9fd908f01ae014201bc01f200240249fc87da801f003c01740318996003401d402f831e007e02b801f001f006c0b1800f22a9007e0758049003e00bc7e4401f80ae058c804801f0092063404883fb0826105c20c8fa710d20b8401882d914ba378c7e88f991e5604ec03f8fd91f6e3dc41e281e1008a013404680db1f8212b4029837f111610bc01b80fd022a0052029c4e1029a306a026c163000639143ee81870e56003c39b821f012d01161298045000639143ee964e808b02341388fc1002a011401b92391b11012e2588c1b252e0252024c0e7009203ac804827b0062322a024c0eb1a2100ee2258bf2806300ec898402f8122002600484550072009e804807d1dc100860a483548013012c07894551aa2503c000818f000e058c22a800902fe05f40158139004e457c9c7800f06ca03fc026819d001a0082013c491005600742c58813001a112c010cce517e50026025802128aa063c8aa801d1aa2503c000800720121704236802b027212442c58813004e035c5c783b7001a00bc004811b183622e42709520804f000400383ed031252bc09f819122da10dc084402187da00844614009806204e2000c0c70012063c804800100d6014a004c00900a60124804801b00c6148401380d312e2013465b8966804f1794142900900a6018c290802700121bc4078805b057e34cca9589770c1e517a031c0532012009c004801b1a66012460d896b0d121794960804d1369009e804800900c6006c0134063843e00240298049091201348b48485130e1414054860d0a4a1a942784053933200b4024c0c70012023c4cc805300924002029c0530009003600683191e0612c485a405b80b6007a030c0b50c11014e004822505ca25ec1928026809700b4023cad5007303c4075802d80ae0474042802d0072011c025805311c652242bd405380a63e22025c047005a402403e804b009f19ec09c404b83060d44058811d0e02095403794d1011205e2023c03906a202c4016900900fa04740258183008e01bca688503011219ec0bc8700808f00640158e5b1dc2134c37e8131016e011c06f404b816204740169009030204e433a867b091212443808a7300ee486402588a5009e02c4015811d02523a54041858b00f1013e2108806809701f408e80b1030204e4244867b0e0219d45398077243201d40168039291216dc1a881631f9a3e4471f8f251d163eec098808108720b240e58b011a2a013c6ee81330ce500e61a880b1060a4e5c9d8809911c611b403082d900962e1c58a803901f21bf431880b28097047418282d905ae4ec4471802b01620ebc04c82c9272e00b4804807d030604e458e869919d219ec011808b011236f438092b700e205e406693092aae3b8c06881a7009652841d58b5903b20292030c30508da238c0588061005a04e433d8183003203544ad80c280c3522403d402d80fa1bc40498073261a13f427f942922d212441fc845100c200b41a7806902964e5c9d8806319e611f40c9406989fa00c633d8031003d00b604986f100fa01cc986942922d213fc1fc84fd09221144030867b005a19d4034806d127e04f2030d009000217c412480610256026c76a8e3102e63d7204dc09b1e1a38a42998f04813705940b48e6880e701a40158073021a037c27c804680e704e424888c30d0618240394093823a021638492070cf60432041c14f07d6174a03ec10709dd01ce00f80698032015a02ec05d012200be02b805d005e062406b915507da007c004810d013211b433d893f00d201cc848815b02d501ce00f83b705d60bb406f8241045e400409180f480d3455400f846d20120024017818901ae115409a80690a723d340ab83b720ce) (q (ReplayFast.packedGroup 4 0xc016815106aa005400280090016107420980f4802b50a40024013827e0172002c0910026003c006818f000e4e3c00880050016000c016816d22d20d540a882452012507c2554013801e00340c78007271e17046a880110006042c21b80cb276e04fc08e835503110046007800302be00340c78007000a000c090800f01c2042c065824b035e024424f400d8016003400880911b750046007800d0006042c00280150ba600440098795002d0056008800f00ae001c9c780030242024400a400d8022003c02b8007271e00140018147003204842bc800c8033000c002814e8027003c02b8007271e000c0708012802b002c0a883550be5004e016800f00060684006815100be3e6a007c00f000a002c0018013007a037c08b82bf002200646db937901ba522c019814107f603fc0a38bbf0056009401180870222074c71284ff1ae244bc20e819d0a624fec0ca882d00b2399c00a88a119ca04bc2e64019801e037c008803d057e001408b80130016015c01480f12c0635442e0952b02fa05fc6b381cb06ca010c00a8c4f141e006412888b88033053402540138016004400d80050016000c00980550cf1004e00780df00ae00640788026801f000c01680c8801b002c1aa8151165500162e88003001a00140078013003a007c06f80210053) (ReplayFast.packedGroup 1 0x40018005001e00340c78007271e3544008810b005a51541f6835502a2503c004931b00260652004c00f001a063c003938f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31163 : (runProg 6 (evenMask 217) (s31163,get4 s31163 0) p31163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31163 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7622 u64 64),(R u1 Z4 1)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨Z1937,(R (R Z5463 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7760 u30 30) u111 111),(R u1 Z186 1)⟩,⟨Z1172,(R Z5055 u124 124),Z1172,Z1172⟩,⟨(R Z2081 u112 112),(R Z5571 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7070 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z459,(R (R Z4349 u27 27) u91 91),Z459,Z459⟩,⟨(R Z1418 u27 27),(R (R Z5211 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R Z5780 u106 106) u124 124),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7264 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z748,(R (R Z4792 u78 78) u112 112),Z748,Z748⟩,⟨Z1735,Z5352,Z1735,Z1735⟩,⟨Z2648,Z6502,Z2648,Z2648⟩,⟨Z3527,(R Z7430 u16 16),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,Z7667,(R u65 Z28 65)⟩,⟨Z1079,(R (R Z4952 u27 27) u91 91),Z1079,Z1079⟩,⟨Z1970,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1970,Z1970⟩,⟨(R u117 Z2846 117),(R Z6900 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z277,Z4156,Z7808,Z277⟩,⟨(R u32 Z1202 32),(R (R Z5091 u27 27) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2159,(R Z5670 u106 106),Z2159,Z2159⟩,⟨(R u121 Z2981 121),Z7123,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z526,(R Z4488 u112 112),Z526,Z526⟩,⟨(R (R Z1498 u77 77) u125 125),(R Z5251 u112 112),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2407,Z5812,Z2407,Z2407⟩,⟨Z3337,(R (R Z7299 u16 16) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4819 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R (R Z5375 u106 106) u112 112),Z1791,Z1791⟩,⟨Z2693,(R (R Z6566 u30 30) u64 64),Z2693,Z2693⟩,⟨Z3594,(R (R Z7449 u16 16) u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R (R Z7694 u30 30) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,Z4991,Z1119,Z1119⟩,⟨Z2010,(R (R Z5504 u27 27) u91 91),Z2010,Z2010⟩,⟨Z2899,(R Z6942 u16 16),Z2899,Z2899⟩⟩,⟨⟨Z330,(R Z4242 u124 124),(R Z7836 u64 64),Z330⟩,⟨(R u121 Z1270 121),Z5134,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z5708 u106 106),Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z7159,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4620,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1562 32),(R Z5275 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6129 u30 30),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3386,(R (R Z7356 u30 30) u77 77),Z3386,Z3386⟩⟩,⟨⟨Z917,(R (R Z4859 u78 78) u106 106),Z917,Z917⟩,⟨(R u4 Z1828 4),Z5407,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R Z6745 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3644,(R (R Z7473 u16 16) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R Z7732 u64 64),(R u4 Z158 4)⟩,⟨Z1147,(R Z5016 u106 106),Z1147,Z1147⟩,⟨Z2039,(R Z5539 u124 124),Z2039,Z2039⟩,⟨(R u57 Z2918 57),Z7018,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4303 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,Z5164,Z1331,Z1331⟩,⟨Z2254,Z5748,Z2254,Z2254⟩,⟨Z3199,(R Z7193 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4751 u78 78),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5316 u27 27) u91 91),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2600,(R Z6334 u16 16),Z2600,Z2600⟩,⟨Z3452,(R (R Z7392 u77 77) u111 111),Z3452,Z3452⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4891 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R (R Z5445 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R (R Z6790 u16 16) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3712,Z7503,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R Z7633 u30 30),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),Z4928,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2818 53),(R Z6853 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4026 u78 78),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u65 Z213 65)⟩,⟨Z1178,(R Z5063 u106 106),Z1178,Z1178⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5654,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2947 57),(R Z7076 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z466,(R (R (R Z4358 u27 27) u91 91) u124 124),Z466,Z466⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5216 u27 27) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2360,(R (R Z5786 u106 106) u124 124),Z2360,Z2360⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7282 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1744,Z5359,Z1744,Z1744⟩,⟨Z2660,Z6518,Z2660,Z2660⟩,⟨Z3539,(R (R Z7434 u16 16) u30 30),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7675 u111 111),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z4957 u27 27) u91 91),Z1103,Z1103⟩,⟨Z1974,(R (R (R Z5492 u27 27) u91 91) u112 112),Z1974,Z1974⟩,⟨Z2878,Z6912,Z2878,Z2878⟩⟩,⟨⟨Z301,(R Z4178 u124 124),Z7818,Z301⟩,⟨Z1212,(R (R Z5096 u27 27) u91 91),Z1212,Z1212⟩,⟨Z2189,Z5678,Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z7131 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4520,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1535,Z5259,Z1535,Z1535⟩,⟨Z2411,Z5816,Z2411,Z2411⟩,⟨Z3352,(R (R (R Z7304 u16 16) u77 77) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z885,(R (R Z4842 u78 78) u112 112),Z885,Z885⟩,⟨Z1802,(R Z5380 u106 106),Z1802,Z1802⟩,⟨(R Z2716 u124 124),(R Z6669 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3614,(R Z7456 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,Z7708,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,Z5000,Z1124,Z1124⟩,⟨(R Z2024 u111 111),(R (R Z5508 u27 27) u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2903,(R Z6961 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z335 4),Z4258,(R (R Z7841 u64 64) u111 111),(R u4 Z335 4)⟩,⟨Z1288,Z5144,Z1288,Z1288⟩,⟨(R Z2236 u111 111),(R Z5716 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1573,(R Z5282 u124 124),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R (R Z7361 u30 30) u64 64) u77 77),Z3415,Z3415⟩⟩,⟨⟨Z956,(R (R Z4864 u78 78) u106 106),Z956,Z956⟩,⟨(R u4 Z1837 4),(R (R Z5420 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R (R Z6764 u16 16) u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3663,(R (R Z7478 u16 16) u64 64),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,(R Z7737 u30 30),(R u68 Z165 68)⟩,⟨Z1154,Z5024,Z1154,Z1154⟩,⟨Z2052,(R Z5547 u106 106),Z2052,Z2052⟩,⟨(R u57 Z2926 57),(R Z7028 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R (R Z4314 u27 27) u91 91),Z387,Z387⟩,⟨Z1336,(R Z5187 u124 124),Z1336,Z1336⟩,⟨Z2264,(R Z5756 u106 106),Z2264,Z2264⟩,⟨(R Z3205 u125 125),(R (R Z7199 u16 16) u111 111),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z718,(R (R Z4758 u78 78) u106 106),Z718,Z718⟩,⟨(R u1 Z1663 1),(R (R Z5321 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6358,Z2607,Z2607⟩,⟨Z3488,(R Z7400 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4898 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R (R Z5450 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2780 117),(R Z6819 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3718,Z7518,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7646 u30 30),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R (R Z4937 u27 27) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2822 53),Z6869,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z248,(R (R Z4062 u27 27) u91 91),(R Z7786 u64 64),Z248⟩,⟨Z1182,(R Z5070 u124 124),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5659,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2951 57),(R (R Z7081 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4366 u27 27) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1469 u30 30),(R (R Z5220 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2364,(R (R Z5799 u112 112) u124 124),Z2364,Z2364⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7287 u111 111),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4808 u27 27) u78 78) u91 91),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1763 u106 106),(R Z5363 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R Z6537 u30 30),Z2665,Z2665⟩,⟨Z3563,(R Z7439 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R Z7681 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1108,(R (R Z4962 u27 27) u91 91),Z1108,Z1108⟩,⟨Z1982,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1982,Z1982⟩,⟨(R Z2884 u64 64),(R Z6927 u77 77),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z310,Z4186,(R Z7824 u111 111),Z310⟩,⟨(R Z1230 u96 96),(R (R Z5100 u27 27) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2196,(R (R Z5690 u112 112) u124 124),Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R (R Z7136 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4574 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5264,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2421,Z5856,Z2421,Z2421⟩,⟨Z3359,(R (R Z7333 u30 30) u77 77),Z3359,Z3359⟩⟩,⟨⟨Z899,(R Z4848 u78 78),Z899,Z899⟩,⟨Z1814,(R Z5387 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2722 53),(R Z6685 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3619,(R Z7462 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3862,(R Z7720 u111 111),(R u4 Z147 4)⟩,⟨Z1128,(R Z5005 u112 112),Z1128,Z1128⟩,⟨(R Z2028 u111 111),Z5528,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2907,Z6983,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z347 4),(R Z4275 u106 106),(R Z7845 u64 64),(R u4 Z347 4)⟩,⟨Z1316,(R Z5153 u106 106),Z1316,Z1316⟩,⟨(R Z2240 u111 111),Z5723,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7173 u16 16) u77 77),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z602,(R Z4698 u124 124),Z602,Z602⟩,⟨Z1599,(R Z5294 u112 112),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6298 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R (R Z7367 u77 77) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4873 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5425 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R (R Z6778 u64 64) u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3679,(R (R Z7482 u16 16) u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R Z7749 u30 30),(R u68 Z169 68)⟩,⟨Z1158,(R (R Z5039 u112 112) u124 124),Z1158,Z1158⟩,⟨Z2060,(R Z5552 u112 112),Z2060,Z2060⟩,⟨(R u121 Z2930 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z5194,Z1340,Z1340⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5760 u106 106),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3211,(R Z7237 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z722,(R (R Z4765 u78 78) u124 124),Z722,Z722⟩,⟨(R u65 Z1698 65),(R (R Z5325 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6394,Z2611,Z2611⟩,⟨Z3495,(R (R Z7410 u16 16) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4903 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),(R Z6829 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3729,(R Z7563 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R Z7650 u30 30),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z4943,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R (R Z5477 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u117 Z2836 117),(R Z6877 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z264,(R (R Z4130 u27 27) u91 91),(R Z7791 u111 111),Z264⟩,⟨(R u32 Z1190 32),Z5076,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2149,(R Z5663 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2955 57),Z7114,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z515,Z4406,Z515,Z515⟩,⟨Z1484,Z5234,Z1484,Z1484⟩,⟨Z2368,(R Z5808 u124 124),Z2368,Z2368⟩,⟨Z3319,(R (R Z7295 u16 16) u77 77),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5370 u124 124),Z1787,Z1787⟩,⟨Z2671,(R Z6550 u30 30),Z2671,Z2671⟩,⟨Z3586,(R (R Z7443 u16 16) u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3831,(R Z7687 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1115,Z4967,Z1115,Z1115⟩,⟨Z1995,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1995,Z1995⟩,⟨Z2894,(R (R Z6936 u16 16) u30 30),Z2894,Z2894⟩⟩,⟨⟨Z323,Z4220,(R (R Z7831 u64 64) u111 111),Z323⟩,⟨Z1235,(R Z5112 u124 124),Z1235,Z1235⟩,⟨Z2212,Z5703,Z2212,Z2212⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7142 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4602,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1555 32),(R (R Z5270 u106 106) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2459,(R Z6061 u30 30),Z2459,Z2459⟩,⟨Z3376,(R Z7344 u77 77),Z3376,Z3376⟩⟩,⟨⟨Z908,(R Z4855 u78 78),Z908,Z908⟩,⟨Z1818,(R Z5398 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z6716 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3635,(R Z7468 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R Z7726 u64 64),(R u4 Z154 4)⟩,⟨Z1135,Z5010,Z1135,Z1135⟩,⟨Z2033,(R Z5532 u106 106),Z2033,Z2033⟩,⟨Z2911,(R (R Z7000 u30 30) u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z366 68),Z4290,(R Z7851 u64 64),(R u68 Z366 68)⟩,⟨Z1326,(R Z5158 u112 112),Z1326,Z1326⟩,⟨Z2245,(R Z5736 u112 112),Z2245,Z2245⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7187 u64 64) u77 77),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z659,(R Z4725 u124 124),Z659,Z659⟩,⟨(R Z1603 u96 96),Z5308,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2576,(R (R Z6310 u16 16) u30 30),Z2576,Z2576⟩,⟨Z3430,(R (R Z7387 u64 64) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4887 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R (R Z5429 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z6784 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3691,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3963 u124 124),(R (R Z7756 u30 30) u111 111),(R u68 Z173 68)⟩,⟨Z1163,Z5047,Z1163,Z1163⟩,⟨Z2072,Z5558,Z2072,Z2072⟩,⟨(R u121 Z2936 121),(R Z7057 u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4342 u27 27) u91 91) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),(R Z5201 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u109 Z2326 109),(R (R Z5772 u106 106) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z7250 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z730 u16 16),(R (R Z4777 u78 78) u112 112),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1720,Z5331,Z1720,Z1720⟩,⟨Z2635,(R Z6454 u30 30),Z2635,Z2635⟩,⟨Z3501,(R Z7423 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z1013 68),Z4909,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5459 u27 27) u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2788 117),(R Z6842 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3758,(R Z7592 u30 30),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7623,(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R Z4922 u27 27) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1945,Z1945⟩,⟨(R u53 Z2809 53),Z6850,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7761 u30 30),(R u65 Z202 65)⟩,⟨Z1174,Z5056,Z1174,Z1174⟩,⟨(R Z2082 u112 112),Z5583,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2944 121),(R Z7071 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z461,(R (R Z4350 u27 27) u91 91),Z461,Z461⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z5782 u106 106),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3259 u125 125),(R Z7277 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1736,(R Z5353 u106 106),Z1736,Z1736⟩,⟨Z2649,Z6510,Z2649,Z2649⟩,⟨Z3530,(R (R Z7431 u16 16) u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R Z7672 u64 64),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z4954 u27 27) u91 91),Z1088,Z1088⟩,⟨Z1971,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1971,Z1971⟩,⟨(R u117 Z2847 117),(R Z6902 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4164 u112 112),(R Z7809 u111 111),(R Z279 u78 78)⟩,⟨Z1205,(R (R (R Z5092 u27 27) u91 91) u106 106),Z1205,Z1205⟩,⟨Z2160,(R Z5671 u106 106),Z2160,Z2160⟩,⟨(R (R Z2998 u106 106) u124 124),Z7124,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z532,(R Z4501 u124 124),Z532,Z532⟩,⟨(R (R Z1499 u77 77) u125 125),Z5254,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2408,Z5813,Z2408,Z2408⟩,⟨Z3339,(R (R Z7301 u16 16) u77 77),Z3339,Z3339⟩⟩,⟨⟨Z859,(R Z4822 u78 78),Z859,Z859⟩,⟨Z1796,(R Z5376 u106 106),Z1796,Z1796⟩,⟨Z2704,Z6610,Z2704,Z2704⟩,⟨Z3595,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1120,(R Z4995 u112 112),Z1120,Z1120⟩,⟨Z2013,(R (R Z5505 u27 27) u91 91),Z2013,Z2013⟩,⟨Z2900,(R (R Z6943 u16 16) u111 111),Z2900,Z2900⟩⟩,⟨⟨Z332,(R Z4244 u124 124),(R Z7837 u111 111),Z332⟩,⟨(R u121 Z1271 121),(R Z5135 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R (R Z5710 u106 106) u112 112),Z2225,Z2225⟩,⟨(R Z3077 u64 64),(R Z7162 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4651 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1563 32),(R Z5276 u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6130 u30 30),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3390,(R (R Z7357 u30 30) u77 77),Z3390,Z3390⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4861 u78 78) u106 106) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),Z5414,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R Z6747 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3647,(R Z7474 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R Z7733 u30 30),(R u68 Z160 68)⟩,⟨Z1150,(R (R Z5018 u106 106) u124 124),Z1150,Z1150⟩,⟨Z2042,Z5540,Z2042,Z2042⟩,⟨(R u57 Z2920 57),(R Z7021 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4306,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1333,(R Z5174 u112 112),Z1333,Z1333⟩,⟨Z2255,(R Z5751 u124 124),Z2255,Z2255⟩,⟨Z3200,(R Z7195 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z705,(R (R (R Z4753 u27 27) u78 78) u91 91),Z705,Z705⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R (R Z5317 u27 27) u91 91) u106 106),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2601,(R (R Z6338 u16 16) u111 111),Z2601,Z2601⟩,⟨Z3456,(R (R Z7394 u64 64) u77 77),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z986 4),(R Z4893 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5447 u27 27) u91 91) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3713,(R Z7511 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7641,(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),Z4932,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2819 53),(R Z6855 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4034 u78 78),(R (R Z7768 u30 30) u64 64),(R u65 Z214 65)⟩,⟨Z1179,Z5064,Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R Z5656 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R Z7077 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z469,(R (R Z4361 u27 27) u91 91),Z469,Z469⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5217 u27 27) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2361,(R (R Z5787 u106 106) u124 124),Z2361,Z2361⟩,⟨Z3292,Z7283,Z3292,Z3292⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4804 u27 27) u78 78) u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1760 u106 106),(R Z5360 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z6526,Z2661,Z2661⟩,⟨Z3540,(R Z7435 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7677 u64 64),(R u65 Z33 65)⟩,⟨Z1104,(R (R (R Z4959 u27 27) u91 91) u112 112),Z1104,Z1104⟩,⟨Z1975,(R (R (R Z5493 u27 27) u91 91) u112 112),Z1975,Z1975⟩,⟨(R Z2880 u64 64),Z6913,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z302,Z4181,Z7819,Z302⟩,⟨Z1221,(R (R Z5097 u27 27) u91 91),Z1221,Z1221⟩,⟨Z2190,Z5679,Z2190,Z2190⟩,⟨(R u57 Z3002 57),(R Z7132 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4562 u106 106) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1544,(R Z5261 u112 112),Z1544,Z1544⟩,⟨Z2418,(R Z5846 u112 112),Z2418,Z2418⟩,⟨Z3353,(R (R (R Z7306 u16 16) u64 64) u77 77),Z3353,Z3353⟩⟩,⟨⟨Z887,(R Z4845 u78 78),Z887,Z887⟩,⟨Z1803,(R Z5381 u106 106),Z1803,Z1803⟩,⟨(R Z2717 u124 124),(R Z6671 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3615,(R Z7457 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,Z7713,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,Z5001,Z1125,Z1125⟩,⟨(R Z2025 u111 111),Z5521,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2904,(R Z6970 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),Z4266,(R Z7842 u64 64),(R u4 Z340 4)⟩,⟨Z1302,(R Z5145 u124 124),Z1302,Z1302⟩,⟨(R Z2237 u111 111),(R Z5718 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7167 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4682 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1593,Z5283,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6193 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R Z7364 u77 77),Z3417,Z3417⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z6768 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3672,(R Z7479 u16 16),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,(R (R Z7738 u30 30) u111 111),(R u68 Z166 68)⟩,⟨Z1155,(R Z5026 u124 124),Z1155,Z1155⟩,⟨Z2053,(R (R Z5548 u106 106) u124 124),Z2053,Z2053⟩,⟨(R u57 Z2927 57),(R Z7030 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4316 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,Z5188,Z1337,Z1337⟩,⟨Z2266,(R Z5757 u106 106),Z2266,Z2266⟩,⟨(R Z3206 u125 125),(R (R Z7201 u16 16) u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z719,(R Z4759 u78 78),Z719,Z719⟩,⟨(R u65 Z1689 65),(R (R Z5322 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z6361 u30 30),Z2608,Z2608⟩,⟨Z3489,(R Z7405 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z999 68),(R Z4899 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),Z6824,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3719,(R Z7521 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R Z7647 u30 30),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z4938,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,(R (R (R Z5474 u27 27) u91 91) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2833 117),Z6870,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z249,(R (R Z4064 u27 27) u91 91),Z7787,Z249⟩,⟨(R u32 Z1184 32),Z5071,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2138,(R Z5660 u124 124),Z2138,Z2138⟩,⟨(R u57 Z2952 57),Z7084,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4367 u27 27) u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),(R (R Z5221 u27 27) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2365,(R Z5800 u112 112),Z2365,Z2365⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7289 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4809 u27 27) u78 78) u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1764 u106 106),Z5364,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z6541 u30 30),Z2666,Z2666⟩,⟨Z3566,(R Z7440 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R Z7682 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1110,(R (R (R Z4963 u27 27) u91 91) u124 124),Z1110,Z1110⟩,⟨Z1984,(R (R Z5497 u27 27) u91 91),Z1984,Z1984⟩,⟨(R Z2885 u64 64),(R Z6928 u77 77),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z315,(R (R Z4194 u27 27) u91 91),Z7825,Z315⟩,⟨(R Z1232 u96 96),(R (R Z5101 u27 27) u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2198,(R Z5691 u112 112),Z2198,Z2198⟩,⟨(R u121 Z3036 121),Z7139,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4578 u106 106) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5265 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2425 u45 45),Z5864,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3372,(R Z7339 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z901,(R (R Z4849 u78 78) u106 106),Z901,Z901⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R Z6686 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3620,(R Z7463 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3863,(R Z7722 u64 64),(R u4 Z149 4)⟩,⟨Z1129,Z5007,Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R Z5529 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2908,(R Z6991 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),(R Z4276 u106 106),(R Z7846 u111 111),(R u4 Z353 4)⟩,⟨Z1317,(R (R Z5154 u106 106) u124 124),Z1317,Z1317⟩,⟨(R Z2241 u111 111),Z5724,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7177 u77 77),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z620,(R Z4709 u124 124),Z620,Z620⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5295 u112 112) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6302 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,(R (R Z7369 u64 64) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4883 u78 78) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5426 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6781 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3683,(R (R Z7483 u16 16) u111 111),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,(R (R Z7751 u30 30) u111 111),(R u68 Z170 68)⟩,⟨Z1160,(R Z5040 u112 112),Z1160,Z1160⟩,⟨Z2062,Z5555,Z2062,Z2062⟩,⟨(R u121 Z2932 121),(R Z7036 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z5197,Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5768 u106 106) u112 112),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3232 u64 64),Z7239,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z723,(R Z4766 u78 78),Z723,Z723⟩,⟨(R u65 Z1700 65),(R (R Z5326 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6398 u64 64),Z2613,Z2613⟩,⟨Z3496,(R Z7418 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u68 Z1008 68),Z4904,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5455 u27 27) u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2785 117),Z6834,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3732,(R Z7568 u30 30),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R (R Z7651 u30 30) u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z4945 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z6878 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z270,Z4134,(R Z7793 u64 64),Z270⟩,⟨(R u32 Z1191 32),Z5079,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2151,(R (R Z5665 u106 106) u112 112),Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R Z7117 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4410 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1495 u125 125),Z5247,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2382 109),Z5809,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3325,(R (R Z7296 u16 16) u77 77),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),(R Z4814 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5371,Z1788,Z1788⟩,⟨Z2677,(R Z6553 u30 30),Z2677,Z2677⟩,⟨Z3589,(R (R Z7444 u16 16) u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R Z7691 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1116,Z4968,Z1116,Z1116⟩,⟨Z1998,(R (R Z5501 u27 27) u91 91),Z1998,Z1998⟩,⟨Z2895,(R Z6939 u16 16),Z2895,Z2895⟩⟩,⟨⟨Z327,Z4230,Z7833,Z327⟩,⟨(R u57 Z1242 57),(R Z5128 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,(R Z5705 u124 124),Z2213,Z2213⟩,⟨Z3072,(R Z7144 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z566 4),(R Z4609 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1556 32),(R Z5271 u106 106),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2465,(R Z6098 u64 64),Z2465,Z2465⟩,⟨Z3382,(R Z7348 u77 77),Z3382,Z3382⟩⟩,⟨⟨Z911,(R (R Z4856 u78 78) u124 124),Z911,Z911⟩,⟨(R u4 Z1822 4),(R Z5399 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z6733 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3637,(R Z7469 u16 16),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R Z7727 u111 111),(R u4 Z155 4)⟩,⟨Z1137,Z5011,Z1137,Z1137⟩,⟨Z2034,Z5533,Z2034,Z2034⟩,⟨(R u57 Z2914 57),(R Z7006 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4298,(R (R Z7852 u64 64) u111 111),(R u68 Z367 68)⟩,⟨Z1328,Z5161,Z1328,Z1328⟩,⟨Z2247,(R Z5737 u112 112),Z2247,Z2247⟩,⟨Z3196,(R Z7190 u16 16),Z3196,Z3196⟩⟩,⟨⟨Z661,(R Z4726 u124 124),Z661,Z661⟩,⟨(R (R Z1604 u91 91) u96 96),Z5309,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2581,(R Z6318 u16 16),Z2581,Z2581⟩,⟨Z3441,(R Z7388 u77 77),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4888 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R (R Z5430 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),(R Z6787 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3707,(R (R Z7488 u16 16) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3978 u78 78),(R Z7757 u30 30),(R u68 Z174 68)⟩,⟨Z1164,Z5049,Z1164,Z1164⟩,⟨(R Z2077 u112 112),(R Z5566 u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2937 121),(R Z7064 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z4344 u27 27) u91 91) u112 112),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1409,Z5207,Z1409,Z1409⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z5773 u106 106) u112 112),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3237,(R Z7252 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z736,(R (R (R Z4784 u27 27) u78 78) u91 91),Z736,Z736⟩,⟨Z1726,(R Z5333 u112 112),Z1726,Z1726⟩,⟨Z2639,Z6469,Z2639,Z2639⟩,⟨Z3503,(R (R Z7424 u16 16) u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z1015 68),Z4910,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R (R Z5460 u27 27) u91 91),Z1924,Z1924⟩,⟨(R u117 Z2789 117),(R Z6843 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3759,(R Z7595 u30 30),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R Z7629 u64 64),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),Z4926,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,(R (R (R (R Z5466 u27 27) u91 91) u106 106) u112 112),Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z6851,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3994 u78 78),(R (R Z7762 u30 30) u64 64),(R u65 Z207 65)⟩,⟨Z1176,(R (R Z5058 u27 27) u91 91),Z1176,Z1176⟩,⟨Z2083,(R Z5585 u124 124),Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7072 u16 16) u30 30),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z462,(R (R Z4354 u27 27) u91 91),Z462,Z462⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5213 u27 27) u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2348,(R (R Z5783 u106 106) u124 124),Z2348,Z2348⟩,⟨(R (R Z3260 u111 111) u125 125),Z7278,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1738,Z5354,Z1738,Z1738⟩,⟨Z2658,Z6513,Z2658,Z2658⟩,⟨Z3531,(R Z7432 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z7673,(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R (R Z4955 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,(R (R (R Z5490 u27 27) u91 91) u112 112),Z1972,Z1972⟩,⟨(R u117 Z2848 117),Z6904,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4166,Z7810,(R Z280 u78 78)⟩,⟨Z1209,(R (R Z5093 u27 27) u91 91),Z1209,Z1209⟩,⟨Z2161,Z5676,Z2161,Z2161⟩,⟨Z2999,Z7126,Z2999,Z2999⟩⟩,⟨⟨(R Z540 u91 91),(R Z4502 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1531,(R Z5255 u124 124),Z1531,Z1531⟩,⟨Z2409,(R Z5814 u124 124),Z2409,Z2409⟩,⟨Z3341,(R (R Z7302 u16 16) u77 77),Z3341,Z3341⟩⟩,⟨⟨Z864,(R (R Z4823 u78 78) u124 124),Z864,Z864⟩,⟨Z1797,(R Z5378 u106 106),Z1797,Z1797⟩,⟨(R Z2713 u124 124),Z6654,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3596,(R (R Z7451 u16 16) u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R Z7702 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1121,Z4998,Z1121,Z1121⟩,⟨Z2016,(R (R (R Z5506 u27 27) u91 91) u124 124),Z2016,Z2016⟩,⟨Z2901,(R (R Z6945 u16 16) u64 64),Z2901,Z2901⟩⟩,⟨⟨Z333,Z4250,Z7838,Z333⟩,⟨(R u121 Z1279 121),Z5136,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R (R Z5714 u106 106) u124 124),Z2230,Z2230⟩,⟨(R Z3078 u64 64),Z7163,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4654 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,(R Z5278 u112 112),Z1568,Z1568⟩,⟨(R (R Z2480 u16 16) u64 64),Z6150,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3412,(R (R Z7358 u30 30) u77 77),Z3412,Z3412⟩⟩,⟨⟨Z940,(R (R Z4862 u78 78) u106 106),Z940,Z940⟩,⟨(R u4 Z1833 4),(R Z5416 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z6749 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3649,(R Z7475 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R Z7735 u30 30),(R u68 Z161 68)⟩,⟨Z1151,(R Z5020 u106 106),Z1151,Z1151⟩,⟨Z2044,Z5541,Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z7023,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4310,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1334,(R (R Z5175 u112 112) u124 124),Z1334,Z1334⟩,⟨Z2256,Z5752,Z2256,Z2256⟩,⟨Z3203,(R Z7197 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z716,(R Z4756 u78 78),Z716,Z716⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5318 u27 27) u91 91),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2602,(R Z6342 u16 16),Z2602,Z2602⟩,⟨Z3458,(R (R (R Z7396 u64 64) u77 77) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u4 Z987 4),(R Z4894 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1877 53),(R (R Z5448 u27 27) u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2762 53),Z6795,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3715,(R Z7512 u30 30),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7642 u64 64),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z4933,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2820 53),Z6859,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4038 u78 78) u124 124),(R Z7779 u111 111),(R Z225 u77 77)⟩,⟨Z1180,(R Z5066 u112 112),Z1180,Z1180⟩,⟨(R u121 Z2125 121),Z5657,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2949 57),(R Z7078 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4362 u27 27) u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5218 u27 27) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2362,(R Z5788 u106 106),Z2362,Z2362⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7284 u111 111),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1761,Z5361,Z1761,Z1761⟩,⟨Z2662,(R Z6530 u64 64),Z2662,Z2662⟩,⟨Z3546,(R Z7436 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7678,(R u65 Z34 65)⟩,⟨Z1105,(R (R Z4960 u27 27) u91 91),Z1105,Z1105⟩,⟨Z1976,(R (R Z5494 u27 27) u91 91),Z1976,Z1976⟩,⟨(R Z2881 u64 64),(R Z6916 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z303,Z4182,Z7821,Z303⟩,⟨Z1224,(R (R Z5098 u27 27) u91 91),Z1224,Z1224⟩,⟨Z2194,(R Z5687 u112 112),Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z7133 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4566 u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5262,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2419,(R (R Z5851 u112 112) u124 124),Z2419,Z2419⟩,⟨Z3355,(R Z7316 u77 77),Z3355,Z3355⟩⟩,⟨⟨Z888,(R (R Z4846 u78 78) u124 124),Z888,Z888⟩,⟨Z1808,(R Z5383 u112 112),Z1808,Z1808⟩,⟨(R Z2718 u124 124),Z6674,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3616,(R (R Z7458 u16 16) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,Z7718,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1126,(R Z5002 u106 106),Z1126,Z1126⟩,⟨Z2026,Z5523,Z2026,Z2026⟩,⟨Z2905,(R Z6972 u30 30),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z341 4),(R Z4273 u106 106),(R Z7843 u111 111),(R u4 Z341 4)⟩,⟨(R Z1310 u30 30),Z5147,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2238 u111 111),Z5721,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3158,(R Z7169 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),(R Z4683 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1594,Z5284,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6253 u30 30) u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R Z7365 u77 77),Z3420,Z3420⟩⟩,⟨⟨Z966,(R (R Z4867 u78 78) u106 106),Z966,Z966⟩,⟨(R u68 Z1848 68),(R (R Z5422 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6775 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3675,(R (R Z7480 u16 16) u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,(R (R Z7740 u30 30) u64 64),(R u68 Z167 68)⟩,⟨Z1156,Z5028,Z1156,Z1156⟩,⟨Z2057,(R Z5549 u106 106),Z2057,Z2057⟩,⟨(R u57 Z2928 57),(R Z7031 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4322 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,Z5189,Z1338,Z1338⟩,⟨Z2267,(R (R Z5758 u106 106) u124 124),Z2267,Z2267⟩,⟨(R Z3207 u125 125),(R Z7226 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z720,(R (R Z4761 u78 78) u112 112),Z720,Z720⟩,⟨(R u65 Z1692 65),(R (R Z5323 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R Z6362 u30 30),Z2609,Z2609⟩,⟨Z3491,(R Z7406 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4900 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5452 u27 27) u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2782 117),Z6825,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3725,(R (R Z7530 u30 30) u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R Z7648 u30 30),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),Z4940,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R (R Z5475 u27 27) u91 91),Z1963,Z1963⟩,⟨(R u117 Z2834 117),(R Z6873 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z250,Z4122,Z7789,Z250⟩,⟨Z1186,Z5072,Z1186,Z1186⟩,⟨Z2140,Z5661,Z2140,Z2140⟩,⟨(R u57 Z2953 57),(R Z7106 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨(R Z1471 u30 30),(R Z5225 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2366,(R Z5801 u112 112),Z2366,Z2366⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7291 u64 64) u111 111),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1765,(R Z5366 u112 112),Z1765,Z1765⟩,⟨Z2667,(R Z6545 u30 30),Z2667,Z2667⟩,⟨Z3570,(R (R Z7441 u16 16) u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R Z7684 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,(R (R Z4964 u27 27) u91 91),Z1113,Z1113⟩,⟨Z1986,(R (R Z5498 u27 27) u91 91),Z1986,Z1986⟩,⟨Z2890,(R (R Z6931 u64 64) u77 77),Z2890,Z2890⟩⟩,⟨⟨Z316,(R (R Z4196 u27 27) u91 91),(R Z7826 u64 64),Z316⟩,⟨(R Z1233 u96 96),Z5106,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2207,(R Z5692 u112 112),Z2207,Z2207⟩,⟨(R u121 Z3037 121),Z7140,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4579 u106 106) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5266,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2455,Z5871,Z2455,Z2455⟩,⟨Z3373,(R (R Z7342 u64 64) u77 77),Z3373,Z3373⟩⟩,⟨⟨Z903,(R Z4850 u78 78),Z903,Z903⟩,⟨Z1816,Z5389,Z1816,Z1816⟩,⟨(R u53 Z2726 53),Z6694,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3632,(R Z7464 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3864,Z7723,(R u4 Z152 4)⟩,⟨Z1132,Z5008,Z1132,Z1132⟩,⟨Z2030,Z5530,Z2030,Z2030⟩,⟨Z2909,(R Z6992 u30 30),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z361 68),Z4280,(R (R Z7847 u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1319,(R Z5155 u106 106),Z1319,Z1319⟩,⟨Z2242,(R Z5732 u112 112),Z2242,Z2242⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7183 u77 77),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4711 u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5296 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6306 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R Z7373 u77 77),Z3427,Z3427⟩⟩,⟨⟨Z970,(R (R Z4885 u78 78) u112 112),Z970,Z970⟩,⟨(R u68 Z1857 68),(R (R Z5427 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R Z6782 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3684,(R Z7484 u16 16),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R (R Z7753 u30 30) u64 64),(R u68 Z171 68)⟩,⟨Z1161,(R Z5041 u112 112),Z1161,Z1161⟩,⟨Z2066,(R Z5556 u124 124),Z2066,Z2066⟩,⟨(R u121 Z2933 121),(R Z7038 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4334 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1405 32),(R Z5198 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5770 u106 106) u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3233 u64 64),Z7243,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z724,(R Z4767 u78 78),Z724,Z724⟩,⟨(R u65 Z1703 65),Z5329,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6409 u30 30),Z2623,Z2623⟩,⟨Z3498,(R Z7419 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4906 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R (R (R Z5457 u27 27) u91 91) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z6835,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3754,(R Z7577 u64 64),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,Z7655,(R u65 Z25 65)⟩,⟨Z1070,Z4948,Z1070,Z1070⟩,⟨Z1968,(R (R Z5479 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u117 Z2844 117),(R Z6880 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4142,(R (R Z7795 u64 64) u111 111),(R Z275 u78 78)⟩,⟨(R u32 Z1197 32),(R (R Z5088 u27 27) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2154,(R Z5666 u106 106),Z2154,Z2154⟩,⟨(R u121 Z2977 121),(R Z7118 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4414,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z5248 u106 106),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z5810,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3327,(R (R (R Z7297 u16 16) u30 30) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z843 65),(R Z4815 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5372,Z1789,Z1789⟩,⟨Z2680,(R (R Z6557 u30 30) u111 111),Z2680,Z2680⟩,⟨Z3591,(R (R Z7447 u16 16) u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R Z7692 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1117,(R Z4972 u112 112),Z1117,Z1117⟩,⟨Z2001,(R (R Z5502 u27 27) u91 91),Z2001,Z2001⟩,⟨Z2896,(R Z6940 u16 16),Z2896,Z2896⟩⟩,⟨⟨Z328,Z4234,(R Z7834 u111 111),Z328⟩,⟨(R u57 Z1254 57),Z5129,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,(R Z5706 u124 124),Z2217,Z2217⟩,⟨(R Z3073 u64 64),Z7148,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4611 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1557 32),(R Z5273 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2475 u64 64),(R Z6110 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3384,(R Z7349 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z913,(R Z4857 u78 78),Z913,Z913⟩,⟨(R u4 Z1825 4),(R Z5401 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6734,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,(R Z7470 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R Z7729 u64 64),(R u4 Z156 4)⟩,⟨Z1140,(R Z5012 u106 106),Z1140,Z1140⟩,⟨Z2035,(R Z5535 u112 112),Z2035,Z2035⟩,⟨(R u57 Z2916 57),(R Z7008 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4300,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,(R Z5162 u124 124),Z1329,Z1329⟩,⟨Z2248,Z5745,Z2248,Z2248⟩,⟨Z3197,(R Z7191 u16 16),Z3197,Z3197⟩⟩,⟨⟨Z670,(R (R (R Z4736 u27 27) u78 78) u91 91),Z670,Z670⟩,⟨(R u32 Z1611 32),(R Z5311 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,(R Z6326 u16 16),Z2582,Z2582⟩,⟨Z3445,(R (R Z7389 u77 77) u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u4 Z980 4),(R Z4889 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R (R Z5443 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),(R Z6788 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3708,Z7499,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3982 u78 78),(R (R Z7758 u30 30) u64 64),(R u1 Z176 1)⟩,⟨Z1165,Z5052,Z1165,Z1165⟩,⟨(R Z2078 u112 112),(R Z5568 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2938 121),(R (R Z7065 u77 77) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,(R (R Z4346 u27 27) u91 91),Z440,Z440⟩,⟨(R u32 Z1412 32),(R (R Z5208 u27 27) u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R Z5774 u106 106),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨Z3244,(R (R Z7254 u30 30) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z737,(R Z4787 u78 78),Z737,Z737⟩,⟨Z1729,Z5336,Z1729,Z1729⟩,⟨Z2645,(R Z6493 u30 30),Z2645,Z2645⟩,⟨Z3505,(R Z7428 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1016 68),Z4912,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1928,Z1928⟩,⟨Z2806,(R Z6844 u30 30),Z2806,Z2806⟩,⟨Z3760,(R (R Z7596 u30 30) u64 64),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R (R Z7631 u64 64) u111 111),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z4927 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z6852,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4010 u78 78) u106 106),(R (R Z7765 u30 30) u64 64),(R u65 Z208 65)⟩,⟨Z1177,Z5062,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z5653 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R Z7073 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z464,(R (R Z4356 u27 27) u91 91),Z464,Z464⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5215 u27 27) u91 91) u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2359,(R Z5785 u106 106),Z2359,Z2359⟩,⟨(R (R Z3261 u111 111) u125 125),Z7279,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R (R Z4802 u27 27) u78 78) u91 91),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1741,(R Z5356 u112 112),Z1741,Z1741⟩,⟨Z2659,Z6514,Z2659,Z2659⟩,⟨Z3534,(R (R Z7433 u16 16) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7674,(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z4956 u27 27) u91 91) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),Z1973,Z1973⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨Z281,Z4174,(R Z7811 u64 64),Z281⟩,⟨Z1211,(R (R (R Z5095 u27 27) u91 91) u112 112),Z1211,Z1211⟩,⟨Z2162,(R Z5677 u124 124),Z2162,Z2162⟩,⟨(R u57 Z3000 57),(R Z7127 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z541,(R Z4503 u124 124),Z541,Z541⟩,⟨Z1533,(R Z5258 u106 106),Z1533,Z1533⟩,⟨Z2410,(R Z5815 u124 124),Z2410,Z2410⟩,⟨Z3351,(R (R Z7303 u16 16) u77 77),Z3351,Z3351⟩⟩,⟨⟨Z882,(R Z4838 u78 78),Z882,Z882⟩,⟨Z1799,(R (R Z5379 u106 106) u124 124),Z1799,Z1799⟩,⟨(R Z2714 u124 124),Z6666,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3613,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,Z7707,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1123,(R Z4999 u124 124),Z1123,Z1123⟩,⟨Z2022,(R (R (R Z5507 u27 27) u91 91) u124 124),Z2022,Z2022⟩,⟨Z2902,(R Z6958 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z334,(R (R Z4254 u27 27) u91 91),(R Z7839 u64 64),Z334⟩,⟨(R u121 Z1280 121),Z5139,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z5715 u106 106),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7165,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4663 u112 112) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1569,Z5281,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6162,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R (R (R Z7359 u30 30) u77 77) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4863 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),(R (R Z5419 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6760,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3651,(R (R Z7476 u16 16) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3879,(R Z7736 u30 30),(R u68 Z164 68)⟩,⟨Z1153,(R Z5022 u112 112),Z1153,Z1153⟩,⟨Z2050,(R Z5542 u106 106),Z2050,Z2050⟩,⟨(R u57 Z2922 57),(R Z7026 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4312,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1335,(R Z5177 u112 112),Z1335,Z1335⟩,⟨Z2258,(R Z5755 u106 106),Z2258,Z2258⟩,⟨Z3204,(R Z7198 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z717,(R Z4757 u78 78),Z717,Z717⟩,⟨Z1659,(R (R (R Z5320 u27 27) u91 91) u112 112),Z1659,Z1659⟩,⟨Z2606,(R (R Z6346 u16 16) u64 64),Z2606,Z2606⟩,⟨Z3460,(R (R Z7397 u64 64) u77 77),Z3460,Z3460⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4895 u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1893 u45 45),(R (R Z5449 u27 27) u91 91),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2763 53),Z6798,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3716,Z7514,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z7643 u30 30),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R Z4934 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z6865,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,(R Z4046 u78 78),(R Z7784 u111 111),Z228⟩,⟨Z1181,Z5068,Z1181,Z1181⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5658,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2950 57),(R (R Z7079 u16 16) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4363 u27 27) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1447,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1447,Z1447⟩,⟨Z2363,(R Z5796 u112 112),Z2363,Z2363⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7286 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z4807 u27 27) u78 78) u91 91),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1762 u106 106),Z5362,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,(R Z6533 u30 30),Z2663,Z2663⟩,⟨Z3550,(R Z7438 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R Z7679 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1107,(R (R Z4961 u27 27) u91 91),Z1107,Z1107⟩,⟨Z1977,(R (R Z5495 u27 27) u91 91),Z1977,Z1977⟩,⟨(R Z2883 u64 64),(R (R Z6917 u16 16) u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z306,Z4183,(R Z7822 u64 64),Z306⟩,⟨(R Z1229 u96 96),(R (R (R Z5099 u27 27) u91 91) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2195,(R Z5689 u112 112),Z2195,Z2195⟩,⟨(R u57 Z3011 57),(R (R Z7134 u30 30) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R Z4567 u106 106),Z546,Z546⟩,⟨(R Z1548 u96 96),Z5263,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2420,(R Z5852 u112 112),Z2420,Z2420⟩,⟨Z3357,(R Z7328 u77 77),Z3357,Z3357⟩⟩,⟨⟨Z895,(R Z4847 u78 78),Z895,Z895⟩,⟨Z1813,Z5386,Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z6682,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3617,(R (R Z7460 u16 16) u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,Z7719,(R u4 Z145 4)⟩,⟨Z1127,Z5003,Z1127,Z1127⟩,⟨(R Z2027 u111 111),(R Z5525 u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2906,(R Z6981 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z346 4),(R Z4274 u106 106),Z7844,(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),(R Z5148 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2239,(R Z5722 u124 124),Z2239,Z2239⟩,⟨(R Z3179 u64 64),(R (R Z7171 u64 64) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4694,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1595,(R Z5293 u112 112),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6294 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z7366 u77 77),Z3422,Z3422⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4869 u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R (R (R Z5424 u27 27) u91 91) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R (R Z6776 u77 77) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3677,(R Z7481 u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R (R Z7747 u30 30) u64 64),(R u68 Z168 68)⟩,⟨Z1157,(R Z5038 u112 112),Z1157,Z1157⟩,⟨Z2059,(R Z5550 u106 106),Z2059,Z2059⟩,⟨(R u57 Z2929 57),(R Z7033 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4326 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R (R Z5193 u27 27) u91 91),Z1339,Z1339⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5759 u106 106),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R Z3209 u125 125),Z7232,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z721,(R Z4764 u78 78),Z721,Z721⟩,⟨(R u65 Z1694 65),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z6382,Z2610,Z2610⟩,⟨Z3493,(R Z7407 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R (R Z5453 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2783 117),(R Z6828 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3726,(R Z7558 u111 111),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R (R Z7649 u30 30) u111 111),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),Z4941,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,(R (R Z5476 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u117 Z2835 117),Z6874,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z251,Z4126,(R Z7790 u64 64),Z251⟩,⟨(R u32 Z1187 32),(R (R Z5073 u27 27) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2147,Z5662,Z2147,Z2147⟩,⟨(R u57 Z2954 57),(R Z7108 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4398,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1475,Z5226,Z1475,Z1475⟩,⟨Z2367,(R Z5804 u124 124),Z2367,Z2367⟩,⟨Z3317,(R Z7292 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5369,Z1782,Z1782⟩,⟨Z2668,(R Z6549 u30 30),Z2668,Z2668⟩,⟨Z3585,(R Z7442 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R (R Z7686 u64 64) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,(R (R Z4965 u27 27) u91 91),Z1114,Z1114⟩,⟨Z1992,(R (R Z5499 u27 27) u91 91),Z1992,Z1992⟩,⟨Z2893,(R Z6935 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z322,(R Z4214 u106 106),(R Z7827 u111 111),Z322⟩,⟨(R Z1234 u96 96),Z5109,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2210,Z5701,Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z7141,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4583 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,(R Z5268 u106 106),Z1553,Z1553⟩,⟨Z2456,(R Z5989 u30 30),Z2456,Z2456⟩,⟨Z3375,(R (R Z7343 u30 30) u77 77),Z3375,Z3375⟩⟩,⟨⟨Z905,(R (R Z4852 u78 78) u112 112),Z905,Z905⟩,⟨Z1817,(R Z5397 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R Z6710 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,(R (R Z7467 u16 16) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R Z7724 u111 111),(R u4 Z153 4)⟩,⟨Z1134,(R Z5009 u124 124),Z1134,Z1134⟩,⟨Z2032,Z5531,Z2032,Z2032⟩,⟨Z2910,(R Z6996 u30 30),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z365 68),(R Z4286 u112 112),(R Z7848 u64 64),(R u68 Z365 68)⟩,⟨Z1325,(R Z5156 u106 106),Z1325,Z1325⟩,⟨Z2243,(R (R Z5735 u112 112) u124 124),Z2243,Z2243⟩,⟨(R Z3183 u30 30),(R Z7184 u77 77),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z657,(R Z4722 u124 124),Z657,Z657⟩,⟨(R (R Z1602 u91 91) u96 96),Z5302,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2560,(R (R Z6309 u16 16) u30 30),Z2560,Z2560⟩,⟨Z3428,(R Z7384 u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R (R Z6783 u16 16) u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3689,(R (R Z7485 u16 16) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3935 u106 106),(R Z7754 u30 30),(R u68 Z172 68)⟩,⟨Z1162,Z5046,Z1162,Z1162⟩,⟨Z2068,Z5557,Z2068,Z2068⟩,⟨(R u121 Z2934 121),(R (R Z7053 u16 16) u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4335 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1406 32),Z5199,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z5771 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z725,(R (R (R Z4769 u27 27) u78 78) u91 91),Z725,Z725⟩,⟨Z1712,(R Z5330 u106 106),Z1712,Z1712⟩,⟨Z2634,(R Z6453 u30 30),Z2634,Z2634⟩,⟨Z3500,(R (R Z7422 u16 16) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z1012 68),Z4907,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5458 u27 27) u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2787 117),(R Z6838 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3756,(R Z7587 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R Z7666 u64 64),(R u65 Z27 65)⟩,⟨Z1076,Z4951,Z1076,Z1076⟩,⟨Z1969,(R (R Z5480 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u117 Z2845 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4150 u106 106),(R Z7802 u64 64),(R Z276 u78 78)⟩,⟨(R u32 Z1200 32),(R (R Z5090 u27 27) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2157,(R (R Z5669 u106 106) u124 124),Z2157,Z2157⟩,⟨(R u121 Z2979 121),Z7120,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z523,(R Z4486 u112 112),Z523,Z523⟩,⟨(R (R Z1497 u77 77) u125 125),Z5249,(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2406,(R Z5811 u124 124),Z2406,Z2406⟩,⟨Z3331,(R (R Z7298 u16 16) u77 77),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4816 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5373 u106 106),Z1790,Z1790⟩,⟨Z2690,(R Z6561 u30 30),Z2690,Z2690⟩,⟨Z3593,(R (R Z7448 u16 16) u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R Z7693 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,(R Z4976 u124 124),Z1118,Z1118⟩,⟨Z2007,(R (R (R Z5503 u27 27) u91 91) u124 124),Z2007,Z2007⟩,⟨Z2897,(R Z6941 u16 16),Z2897,Z2897⟩⟩,⟨⟨Z329,Z4238,Z7835,Z329⟩,⟨(R u121 Z1268 121),(R Z5131 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z5707,Z2223,Z2223⟩,⟨(R Z3074 u64 64),(R Z7151 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4616,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1561 32),(R (R Z5274 u106 106) u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6126,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3385,(R (R Z7352 u64 64) u77 77),Z3385,Z3385⟩⟩,⟨⟨Z914,(R Z4858 u78 78),Z914,Z914⟩,⟨(R u4 Z1827 4),(R Z5402 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z6737,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,(R (R Z7471 u16 16) u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R (R Z7731 u64 64) u111 111),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z5014 u106 106) u112 112),Z1146,Z1146⟩,⟨Z2038,Z5538,Z2038,Z2038⟩,⟨(R u57 Z2917 57),(R Z7015 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4302 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,Z5163,Z1330,Z1330⟩,⟨Z2253,Z5746,Z2253,Z2253⟩,⟨Z3198,(R (R Z7192 u16 16) u30 30),Z3198,Z3198⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4749 u78 78),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5313 u27 27) u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2585,(R Z6330 u16 16),Z2585,Z2585⟩,⟨Z3446,(R (R Z7391 u64 64) u77 77),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z982 4),(R Z4890 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),(R Z6789 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3710,(R Z7502 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z3986 u78 78),(R Z7759 u30 30),(R u1 Z180 1)⟩,⟨Z1169,Z5053,Z1169,Z1169⟩,⟨(R Z2080 u112 112),(R (R Z5569 u112 112) u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2942 121),(R (R Z7067 u64 64) u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z453,(R (R Z4348 u27 27) u91 91),Z453,Z453⟩,⟨(R u32 Z1413 32),(R (R Z5210 u27 27) u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R Z5776 u106 106) u124 124),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3246,(R (R Z7256 u30 30) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z739,(R Z4788 u78 78),Z739,Z739⟩,⟨Z1734,Z5339,Z1734,Z1734⟩,⟨Z2646,(R Z6494 u30 30),Z2646,Z2646⟩,⟨Z3506,(R Z7429 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z1018,(R Z4918 u124 124),Z1018,Z1018⟩,⟨Z1935,(R (R Z5462 u27 27) u91 91),Z1935,Z1935⟩,⟨(R u53 Z2807 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3761,Z7619,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31163 ok31163)
