import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 990896381156114446) (lf 90117)) (node (lf 783718705347707014) (lf 102262634922012) (lf 8560262131081817030716) (lf 783718705347707014)) (node (lf 14564335817) (lf 1026919677798547508) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 1022398488668962828) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 9060384796) (lf 720658410059857942) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 139646433427484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 102262635184186) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 1022425977399590938) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 98964972961844) (lf 1044936279357980704) (lf 14161191059)) (node (lf 1396180759832051750) (lf 10603987034) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 103972048106303450790821912) (lf 963883575995449422) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260675) (lf 127558584041576) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477275) (lf 126452897808486) (lf 101166881685552) (lf 33537319477275)) (node (lf 139650795946142) (lf 95665028497454) (lf 139650795946142) (lf 139650795946142)) (node (lf 8781695141208057757862) (lf 1026938369496318038) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 6936669403027247153164) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3441009) (lf 5903651739295679725588) (lf 1204363)) (node (lf 11879653541) (lf 1026933971449659420) (lf 1153030369411907652) (lf 11879653541)) (node (lf 44535388872717) (lf 1144013269855060020) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 140754333827084) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797105876965343236) (lf 139646903238684) (lf 1153049058022850582) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 1026919681690992692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933443) (lf 9371981919621785370682) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264484952) (lf 124809335013408) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 83572884127876) (lf 1144016568860000314) (lf 7674737335355692335136) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 126454441377894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913244364) (lf 1135020364117311566) (lf 16913244364) (lf 16913244364)) (node (lf 3162383) (lf 1022425980218163268) (lf 3162383) (lf 3162383))) (node (node (lf 87421577519247) (lf 112160789856284) (lf 1153040263674527792) (lf 87421577519247)) (node (lf 14161600707) (lf 1026916379263762478) (lf 14161600707) (lf 14161600707)) (node (lf 128108541542568) (lf 1135024762164019286) (lf 128108541542568) (lf 128108541542568)) (node (lf 3293509) (lf 846777894411141132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 122887) (lf 3473785) (lf 1153018271562596372) (lf 122887)) (node (lf 11745452195) (lf 117654187327516) (lf 990910679236673616) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 9372080995515052818484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 124806918995988) (lf 2023669) (lf 2023669))) (node (node (lf 7600770206283894702214) (lf 10604306552) (lf 7674692296060883664922) (lf 7600770206283894702214)) (node (lf 483379) (lf 1144016570537721914) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 112158239785036) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 1022420480646676518) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5972893719) (lf 139646433132549) (lf 1153049058693939232) (lf 5972893719)) (node (lf 8389107771) (lf 810743597954924590) (lf 8389107771) (lf 8389107771)) (node (lf 53332689952801) (lf 6443188308) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 124809066037336) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164750401552) (lf 95663149137948) (lf 120959031246910) (lf 10625756950164750401552)) (node (lf 98530627489893313900199942) (lf 1135002771931463726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 139646433427546) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 972854491634925580) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 3473791) (lf 891794096388620308) (lf 1253511)) (node (lf 12684927117) (lf 7516979228) (lf 17181671518) (lf 12684927117)) (node (lf 131405666967751) (lf 1026922976333430842) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 124806919012374) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 95666572230702) (lf 1153049058291286042) (lf 14026940559)) (node (lf 103915996995749) (lf 117658348077140) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270019068102) (lf 1135019264605683788) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304358953199) (lf 1044959919931719728) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 50029725442067) (lf 139646433181703) (lf 7969840207837843128358) (lf 50029725442067)) (node (lf 8523341883) (lf 7896125293534955274286) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1144039658134208596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 7674485122781442850828) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 98962489376796) (lf 17181671608) (lf 55528894308389)) (node (lf 5436416071) (lf 918833287546896436) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 1135032458745348196) (lf 7584194661) (lf 7584194661)) (node (lf 3359067) (lf 720654012013346830) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3359079) (lf 7969885230639977381902) (lf 548871)) (node (lf 1035923583015338118) (lf 112155823800348) (lf 140750105591868) (lf 1035923583015338118)) (node (lf 5302231115) (lf 1144013269855010868) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1022407284762116108) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 6442680325) (lf 1153018271696814102) (lf 11476770955)) (node (lf 97318524510351) (lf 927837191353778222) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461164236816) (lf 1035930175722487866) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800663) (lf 124804905287706) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1144013269854748677) (lf 7969840204539308245024) (lf 12013756563)) (node (lf 12416614568) (lf 138549069316186) (lf 12416614568) (lf 12416614568)) (node (lf 14564376728) (lf 963883577471844430) (lf 14564376728) (lf 14564376728)) (node (lf 3547567) (lf 1022424880169648188) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 8053981191) (lf 990896383437815856) (lf 18143888187405)) (node (lf 4094042145) (lf 963865983809404974) (lf 4094042145) (lf 4094042145)) (node (lf 62129454243941) (lf 1135024762163822678) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 6493974566855176880140) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3539313) (lf 990876590349172756) (lf 1597587)) (node (lf 15637815465) (lf 1135020364117164060) (lf 140752253911108) (lf 15637815465)) (node (lf 114912724082829) (lf 98964100350004) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 1022413881966198798) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 918813498284261508) (lf 98966650806324) (lf 7969714100451206758426) (lf 918813498284261508)) (node (lf 3288719377) (lf 1135006072748081204) (lf 3288719377) (lf 3288719377)) (node (lf 6107586579) (lf 1144016568390189114) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 1022408385884373028) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 1135019265209892940) (lf 990906277968871456) (lf 1237015)) (node (lf 105016045559963) (lf 138549069316208) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 113257751642190) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 1022431477910601798) (lf 3326223) (lf 3326223))) (node (node (lf 7010483411371519295630) (lf 10603937820) (lf 140749300285488) (lf 7010483411371519295630)) (node (lf 55531042086981) (lf 1135002771931267118) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108407095464) (lf 126450683084890) (lf 128108407095464) (lf 128108407095464)) (node (lf 3260743) (lf 1044936278015803404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171591) (lf 3219847) (lf 936849887495585812) (lf 1171591)) (node (lf 11879669925) (lf 117655797940252) (lf 120960238469200) (lf 11879669925)) (node (lf 8707854109071898083468) (lf 9371864826031473524794) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 1022425976996937748) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 810743599364210734) (lf 1153025968546758682) (lf 2214731791)) (node (lf 12148170915) (lf 1035940075085283404) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 963882476886474828) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664395965) (lf 1022435873809694758) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893333) (lf 117656804786262) (lf 1153035864822644772) (lf 10268893333)) (node (lf 4094074909) (lf 7600896323561772761134) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457250336) (lf 8053801044) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 140752723837016) (lf 3178785) (lf 3178785))) (node (node (lf 10805821584) (lf 1026916379263352860) (lf 120959433900100) (lf 10805821584)) (node (lf 118211393167559) (lf 7600896326860307644468) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056429) (lf 1135032458745249888) (lf 2056429) (lf 2056429)) (node (lf 3424597) (lf 140746884366348) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253509) (lf 10604306460) (lf 8560226080294565445652) (lf 1253509)) (node (lf 1062952877965000868) (lf 1035953265466703900) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405532684431) (lf 1144016568389894202) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131061) (lf 1022435872735952918) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 918833285130780677) (lf 1153012774809681952) (lf 11879587985)) (node (lf 134702859493557) (lf 10604118100) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004270018969750) (lf 1035940071998275660) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445881521099734106302) (lf 124807187726396) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707979) (lf 7516979207) (lf 1153025969352065062) (lf 50031738707979)) (node (lf 4228341807) (lf 927837186387722286) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 8053981268) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 5903624713299868942348) (lf 3440943) (lf 3440943))) (node (node (lf 12148056227) (lf 98964099989532) (lf 7969849227131725791292) (lf 12148056227)) (node (lf 5973286981) (lf 927840484922605620) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 9372081021903331885156) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 7305658328797149446158) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3539303) (lf 972855591146553358) (lf 548899)) (node (lf 7046766631) (lf 1026932871938015260) (lf 7969930293024530235454) (lf 7046766631)) (node (lf 6107521035) (lf 963869284357554228) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 1022420478901846028) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 8926396444) (lf 7969840199041750106134) (lf 13624270987)) (node (lf 131404458762415) (lf 95668115800110) (lf 131404458762415) (lf 131404458762415)) (node (lf 941365585509941392) (lf 1144016568389992506) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974935) (lf 1022413883174158368) (lf 974935) (lf 974935))) (node (node (lf 46731190542357) (lf 927843786880041018) (lf 1153024869437767712) (lf 46731190542357)) (node (lf 101716906541208) (lf 138549069316192) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002698) (lf 113256140849230) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227913) (lf 124809335242812) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799962132) (lf 138547391594616) (lf 8560181059691454447664) (lf 10478020867438799962132)) (node (lf 1441185969645944864) (lf 963865985822670894) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454243881) (lf 1026938370838528086) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408193) (lf 7969714092754625363980) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106501) (lf 3473779) (lf 7674566191972782178324) (lf 106501)) (node (lf 3959808043) (lf 6443139100) (lf 936857580453101638) (lf 3959808043)) (node (lf 121510062301381) (lf 9371972909123995729972) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 1044959917650018318) (lf 958515) (lf 958515))) (node (node (lf 9961593089371192508422) (lf 10604290132) (lf 1153009475872096282) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 102265185271866) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117661905731730) (lf 9298086866831360507980) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056379) (lf 1022425978070679588) (lf 2056379) (lf 2056379))) (node (node (lf 118208171532435) (lf 113258624122958) (lf 990910676015448096) (lf 118208171532435)) (node (lf 9224227824150620029098) (lf 1144052854421438588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 9372081009808703979598) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 1044959921408114758) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802154638) (lf 10604118044) (lf 936852088934760508) (lf 855771900802154638)) (node (lf 918844288368394372) (lf 1026916380605972526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893003) (lf 139646433230938) (lf 893003) (lf 893003)) (node (lf 3440973) (lf 990895281510252556) (lf 3440973) (lf 3440973)))) (node (node (node (lf 139271) (lf 3441021) (lf 7010609506107596963860) (lf 139271)) (node (lf 11476967565) (lf 125351037190172) (lf 1153049061915164752) (lf 11476967565)) (node (lf 52232238784527) (lf 927843784262795322) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 124804502634516) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 95666437783598) (lf 936833391197290522) (lf 3288473613)) (node (lf 837768498751226002) (lf 113260301549646) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151126) (lf 9371909871923351961676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513899808129212) (lf 124806919225392) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805780629) (lf 6443188231) (lf 6936768496512700645414) (lf 10805780629)) (node (lf 12685107381) (lf 837765194645454894) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 126450683084884) (lf 811075) (lf 811075)) (node (lf 3326241) (lf 17181728988) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 1135002771930857500) (lf 120960239206480) (lf 2617548835)) (node (lf 127008023109831) (lf 837768493180338228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 1135033558256894048) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 1153002877996924942) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384593) (lf 98964972404764) (lf 120956211937300) (lf 1384593)) (node (lf 1062952877964951692) (lf 1144039658134208540) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1071971074416656526) (lf 963872582355566650) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852564565) (lf 140752723296278) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 927840488345157684) (lf 990888685782564896) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 117658348109910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 1144026463994773580) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249059068) (lf 124807858815046) (lf 17249059068) (lf 17249059068))) (node (node (lf 102815008776331) (lf 1035953267547095140) (lf 1153040263003439142) (lf 102815008776331)) (node (lf 105015911243935) (lf 927837188266770478) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 139646433427540) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 7674512144379207122956) (lf 3391797) (lf 3391797))) (node (node (lf 15369412773) (lf 927843783054671900) (lf 990899682778054716) (lf 15369412773)) (node (lf 7047159881) (lf 8486430114392524308532) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 1135033558257041510) (lf 1941733) (lf 1941733)) (node (lf 3375457) (lf 6936768483318561112078) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1153049057485979662) (lf 1335429)) (node (lf 11342766245) (lf 113255335444508) (lf 140752253861950) (lf 11342766245)) (node (lf 13893198019) (lf 1035926877187555380) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 1022435872064864268) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 8053293063) (lf 936831192174034966) (lf 1155085)) (node (lf 7010555477762724118670) (lf 98966650388532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912656949392) (lf 9298185936127558189114) (lf 114912656949392) (lf 114912656949392)) (node (lf 66528440295513) (lf 1022424878290599968) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 83418980732527781374738436) (lf 1026922978548154426) (lf 855771896439357472) (lf 83418980732527781374738436)) (node (lf 33539064422427) (lf 125354929750116) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825607806998102042) (lf 1144027563506221134) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 140754334220348) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282395) (lf 1144052852273938439) (lf 936845485825196080) (lf 105014166282395)) (node (lf 4765294659) (lf 1035923578652672046) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 9371981935014948159574) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 1153009474932572172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3375481) (lf 8560009907512451268628) (lf 1155205)) (node (lf 1433771) (lf 8053751836) (lf 1153040265150922822) (lf 1433771)) (node (lf 130306155323533) (lf 98964100481076) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 1022405086275698708) (lf 811091) (lf 811091))) (node (node (lf 96217938911371) (lf 126454441500774) (lf 846777895350665242) (lf 96217938911371)) (node (lf 1466419) (lf 1035930179480633402) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 112156629172300) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756220) (lf 124805576376356) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963857191877664902) (lf 125353251864660) (lf 120957017243680) (lf 963857191877664902)) (node (lf 9224227823600260169882) (lf 810743596075876398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 1035945568885194836) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 124808529166416) (lf 3227927) (lf 3227927))) (node (node (lf 2214830097) (lf 810743593928343580) (lf 1044938479991849020) (lf 2214830097)) (node (lf 1026932878649892996) (lf 1035923579860729902) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909355) (lf 8053981274) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 1153030365653811212) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335897) (lf 3359103) (lf 1153024868632461332) (lf 335897)) (node (lf 15906250917) (lf 138546787336220) (lf 1044953867785846872) (lf 15906250917)) (node (lf 100949364644900102929465358) (lf 927843785873408058) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859795) (lf 1022405086409916438) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 120956614590490) (lf 5436219409)) (node (lf 11363716799950764785700) (lf 113260301779022) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441649815) (lf 1026932871938179148) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 1022431476434206768) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563942553) (lf 9060614234) (lf 855785095410728998) (lf 14563942553)) (node (lf 138551150198964) (lf 837765196256067630) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 139646433230932) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 140753059471464) (lf 3260709) (lf 3260709))) (node (node (lf 12013838499) (lf 927840484519739420) (lf 118759604600920) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 9371783757939645825076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056395) (lf 139646433427552) (lf 2056395) (lf 2056395)) (node (lf 3227993) (lf 990876589946519566) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646761) (lf 102263641554972) (lf 1153049057888632852) (lf 1646761)) (node (lf 26941189316623) (lf 8053981212) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 102261024571450) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549813) (lf 1022413882771505178) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570224147) (lf 98965106982964) (lf 936849888300892192) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 117658348290134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 113255738146894) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105598) (lf 14765457507) (lf 2105598) (lf 2105598))) (node (node (lf 102265185853578) (lf 1135032459349426276) (lf 846777896827060272) (lf 102265185853578)) (node (lf 105015844126878) (lf 963865983540953134) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563297027211302) (lf 117655261102166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 5903633720499123699724) (lf 3408183) (lf 3408183))) (node (node (lf 3154436131) (lf 102261024309276) (lf 936852082894962748) (lf 3154436131)) (node (lf 15638012103) (lf 9371873829932193398836) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 139646433427568) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 846777894545358862) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 855762000834707470) (lf 286725)) (node (lf 8486285992611741450374) (lf 1135009369000722460) (lf 1153040264479834172) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1035926877187506228) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 1022399588180606988) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812062219) (lf 8926216220) (lf 1153009475603660822) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 1144052852273938460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 1135009369000984634) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 1022431474957811738) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1135006070465789957) (lf 140749837697056) (lf 10403111059)) (node (lf 1396180759832051734) (lf 125354929586266) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 103972048137830297584074776) (lf 963883576398102606) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326211) (lf 17181376611) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 1135033558861054054) (lf 1044936280431722544) (lf 15944730714125)) (node (lf 4228358193) (lf 95665565368366) (lf 4228358193) (lf 4228358193)) (node (lf 9076843046387410583718) (lf 1035945568885276758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 7969687071156861091852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3457393) (lf 828747003763834900) (lf 1335435)) (node (lf 12416524453) (lf 1035941170838618140) (lf 8560226106682844512324) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 1026919677798645812) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992432) (lf 1022399588314824718) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797112474236461060) (lf 139646432673799) (lf 828750302701420570) (lf 9887797112474236461060)) (node (lf 8781505959233624260750) (lf 1035926880945750068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 102262635364410) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988130267224) (lf 124805307940896) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 810731505810817156) (lf 1026932874152804428) (lf 891800693458386976) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 1135033560538775654) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16913244364) (lf 1144027563506270286) (lf 16913244364) (lf 16913244364)) (node (lf 3211535) (lf 124809335308356) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 113260301500444) (lf 120958090985520) (lf 105014032031895)) (node (lf 14161633475) (lf 1035923578652721198) (lf 14161633475) (lf 14161633475)) (node (lf 1049465172316979368) (lf 1144031961552978006) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 855785093665898508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3506553) (lf 846777894948012052) (lf 188423)) (node (lf 12550791339) (lf 1026938369496236060) (lf 972891875030270032) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 918836584202731578) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 846758100450377748) (lf 2056437) (lf 2056437))) (node (node (lf 7600842263877932630150) (lf 138549069406332) (lf 7969840201240773361690) (lf 7600842263877932630150)) (node (lf 417827) (lf 112160789921868) (lf 417827) (lf 417827)) (node (lf 48934106587159) (lf 1135019264605585484) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304224653533) (lf 1022424878693253158) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214797333) (lf 139646903238740) (lf 1153018272636338212) (lf 2214797333)) (node (lf 33539064504349) (lf 9297969756748374245422) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287299617) (lf 125351037190228) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 1044959922616074328) (lf 3244315) (lf 3244315))) (node (node (lf 88521290481808) (lf 963865983540641820) (lf 104465953439806) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 1144009971320422446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 1144052852273938522) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342673) (lf 1153040261258608652) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 3506559) (lf 1153030366190682132) (lf 1384583)) (node (lf 15906349221) (lf 8053850140) (lf 140753059414120) (lf 15906349221)) (node (lf 114912858267791) (lf 1035930175722389562) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389599349) (lf 1022420479572934678) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 95666438078510) (lf 1153011675298037792) (lf 10805715085)) (node (lf 99517816152213) (lf 10603937876) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 1144026463994642508) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304358953151) (lf 140752723509296) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 50029725442059) (lf 139647037456474) (lf 1153024869840420902) (lf 50029725442059)) (node (lf 516143) (lf 918829987938271278) (lf 516143) (lf 516143)) (node (lf 107598678076773038304280612) (lf 126451354222676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 990869992742436876) (lf 3260711) (lf 3260711))) (node (node (lf 10773132748219717271556) (lf 1026919677798285340) (lf 17181376606) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 918833288083767348) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 1144039658134306916) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 8560009904213916385294) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 1153030365788028942) (lf 155659)) (node (lf 1384489) (lf 963882476215304220) (lf 1153049060572987452) (lf 1384489)) (node (lf 6107537483) (lf 963869282344288308) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 1022408384273760268) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 8926265372) (lf 846777895082229782) (lf 13624254603)) (node (lf 105015240155303) (lf 95668115505198) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858317001) (lf 102262098362426) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040503) (lf 1044959918455324698) (lf 1040503) (lf 1040503))) (node (node (lf 14161240211) (lf 1144013270325116980) (lf 990895282852429856) (lf 14161240211)) (node (lf 12416614552) (lf 139648580960346) (lf 12416614552) (lf 12416614552)) (node (lf 119311374549144) (lf 963883578008715342) (lf 119311374549144) (lf 119311374549144)) (node (lf 3383707) (lf 1022425979681292348) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477269) (lf 9060679792) (lf 1153025970023153712) (lf 33537319477269)) (node (lf 1441185969645944864) (lf 963865984212058158) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500755045) (lf 1144031961552781398) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 828750301761896460) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3359091) (lf 1153006176934510612) (lf 1597603)) (node (lf 15637881001) (lf 1144027563506122780) (lf 140750642462788) (lf 15637881001)) (node (lf 121509793849541) (lf 1135006070466150452) (lf 121509793849541) (lf 121509793849541)) (node (lf 974965) (lf 124806918946830) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 102265185673274) (lf 990879889286758426) (lf 1171471)) (node (lf 7583703087) (lf 1144013272002838580) (lf 7583703087) (lf 7583703087)) (node (lf 102157552558725185994768402) (lf 9372080998813587701818) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007675) (lf 1022413883442593828) (lf 1007675) (lf 1007675))) (node (node (lf 10256777027746147745798) (lf 963883579015348302) (lf 936836689732173856) (lf 10256777027746147745798)) (node (lf 103916399648923) (lf 139648580960368) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 1135020364117442638) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 1022435875957178438) (lf 3178773) (lf 3178773))) (node (node (lf 720663361889681550) (lf 10603986972) (lf 1153049059767681072) (lf 720663361889681550)) (node (lf 97926090784102505085681668) (lf 1144009971320225838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 7516979290) (lf 909421) (lf 909421)) (node (lf 3293511) (lf 140749837533196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 3375485) (lf 120958628298772) (lf 1237127)) (node (lf 12685025451) (lf 1135024762163740700) (lf 1044956073788506192) (lf 12685025451)) (node (lf 1695823) (lf 927843783457488954) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1022431474555158548) (lf 2056439) (lf 2056439))) (node (node (lf 3288473615) (lf 837765197128482862) (lf 891797394923503642) (lf 3288473615)) (node (lf 12148170899) (lf 112160790151244) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 963882477960216652) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131228) (lf 124809335062566) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805780631) (lf 117656670634070) (lf 1153040262869221412) (lf 10805780631)) (node (lf 8389107765) (lf 837765193840148526) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401054597152) (lf 138546787336276) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 15235514462) (lf 3211553) (lf 3211553))) (node (node (lf 88521290481808) (lf 1035923578652311580) (lf 140750643200068) (lf 88521290481808)) (node (lf 118211393151171) (lf 837768492375031860) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 1144039658134208608) (lf 1941707) (lf 1941707)) (node (lf 3490133) (lf 1153049057351761932) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384581) (lf 95666437472284) (lf 1153035863748902932) (lf 1384581)) (node (lf 1062946280492531852) (lf 125351842578460) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1071971074416656582) (lf 963872580879171642) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389566565) (lf 124809334931478) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 918833288956182580) (lf 828759099197227040) (lf 14027071633)) (node (lf 101716973625493) (lf 10604183636) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 1035940072535146572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118619838) (lf 103366442049596) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10404224881745549475850) (lf 8926462048) (lf 891803991993270310) (lf 10404224881745549475850)) (node (lf 8523341883) (lf 7896134300734210031662) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 138546787516500) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 828743704692031500) (lf 3457327) (lf 3457327))) (node (node (lf 15369281699) (lf 1135006070465789980) (lf 990896384243122236) (lf 15369281699)) (node (lf 7047028805) (lf 7896134304032744914996) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 126451891175526) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 990883187016384526) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 1153040261392826382) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 112158239719452) (lf 936853182406590526) (lf 3288670245)) (node (lf 13893214411) (lf 9298122882434240004148) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 1022421578413490188) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 9060614172) (lf 1153024868766679062) (lf 11476885643)) (node (lf 131403519221903) (lf 1135002774213197870) (lf 131403519221903) (lf 131403519221903)) (node (lf 941365585509941392) (lf 8486529196882861523002) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783975) (lf 124806919094304) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 102263507550266) (lf 7674701306558673305632) (lf 46732801155093)) (node (lf 1531963) (lf 139648580960352) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 113257214591054) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260681) (lf 124807186989116) (lf 3260681) (lf 3260681))) (node (node (lf 10478020867438799962124) (lf 139646903238776) (lf 1153030368069730352) (lf 10478020867438799962124)) (node (lf 175926021586976) (lf 9298122879135705120814) (lf 175926021586976) (lf 175926021586976)) (node (lf 66527500754985) (lf 9371972927815693402198) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440961) (lf 990879888347234316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3506547) (lf 7969714097152671875092) (lf 172037)) (node (lf 3154468875) (lf 125351037141020) (lf 8560226107782356140102) (lf 3154468875)) (node (lf 114912724033677) (lf 1035926877858742324) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 140754333843470) (lf 974947) (lf 974947))) (node (node (lf 9961593105863934074886) (lf 10604306516) (lf 8560036932408750424090) (lf 9961593105863934074886)) (node (lf 11879702697) (lf 102265185321018) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 9371873843126332932172) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 1022431475628900388) (lf 2072701) (lf 2072701))) (node (node (lf 711652314142883974) (lf 1144027564110495822) (lf 972865486751203360) (lf 711652314142883974)) (node (lf 9224227824150620029082) (lf 6862999539014284247086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 117653784674388) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 140752723689542) (lf 3293461) (lf 3293461))) (node (node (lf 855771350710796430) (lf 10604183580) (lf 972880885953790012) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 9298185929530488422446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 1035953265466703962) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 846753702068322316) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204817) (lf 3473789) (lf 7674692292762348781588) (lf 204817)) (node (lf 12684976269) (lf 126450683035676) (lf 120960775340120) (lf 12684976269)) (node (lf 52232104501263) (lf 8412643141396086767674) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 1044959918052671508) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 95663149137927) (lf 8560226083593100328986) (lf 5435957261)) (node (lf 1482805) (lf 963883580558852174) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 112156629221452) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 1022420481317765168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393365) (lf 126452897726554) (lf 990888686185218086) (lf 12416393365)) (node (lf 139100906021045) (lf 8412553062806469427246) (lf 139100906021045) (lf 139100906021045)) (node (lf 811043) (lf 7516979284) (lf 811043) (lf 811043)) (node (lf 3178789) (lf 17181925596) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 1144009971319816220) (lf 114361558089808) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 837768494254080052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 8053981280) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 7305586271203111387150) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646737) (lf 98959536390151) (lf 1044956069761974292) (lf 1646737)) (node (lf 1433647) (lf 126451354222620) (lf 1433647) (lf 1433647)) (node (lf 1071971074416623758) (lf 963872582892437562) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564533) (lf 1022405086678351898) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 98964972666932) (lf 1153018272367902752) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 117658348159062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1135019264605880396) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059068) (lf 124808529903696) (lf 17249059068) (lf 17249059068))) (node (node (lf 837756402512576650) (lf 125353251962980) (lf 140752253665318) (lf 837756402512576650)) (node (lf 140200551866543) (lf 927837188803641390) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 1144052852273938516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 990873291277369356) (lf 3424565) (lf 3424565))) (node (node (lf 8412526037914533249156) (lf 102260219002908) (lf 1153029269363392572) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 927840486801653812) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 1144040757646000230) (lf 16980484301) (lf 16980484301)) (node (lf 3408225) (lf 7674638246268285353998) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 5903633724897170210836) (lf 1138823)) (node (lf 11879653543) (lf 963883575726948380) (lf 140750239809598) (lf 11879653543)) (node (lf 13893197963) (lf 98963563429940) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712428351662) (lf 124809334849548) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 42333143965709) (lf 9060679708) (lf 1153035863883120662) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 963869286907691060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9371972912422530613306) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 1022425977802244128) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840614172431630340) (lf 102263507779642) (lf 1153025968949411872) (lf 83418980840614172431630340)) (node (lf 32439015923739) (lf 1135032461027147876) (lf 32439015923739) (lf 32439015923739)) (node (lf 16913244364) (lf 1035941170838765646) (lf 16913244364) (lf 16913244364)) (node (lf 3195149) (lf 1022431477373730878) (lf 3195149) (lf 3195149))) (node (node (lf 88521357582479) (lf 95668115193884) (lf 8560226095687728234544) (lf 88521357582479)) (node (lf 13356277955) (lf 95665028546606) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 117655798153302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 7674638245168773726220) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 3408249) (lf 1153009475469443092) (lf 1220741)) (node (lf 1400995) (lf 138546787287068) (lf 120959567380550) (lf 1400995)) (node (lf 121509793800333) (lf 1135006070466281524) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 1022407285298987028) (lf 811059) (lf 811059))) (node (node (lf 113810124955787) (lf 10604290160) (lf 855785094605422618) (lf 113810124955787)) (node (lf 434227) (lf 102265185501242) (lf 434227) (lf 434227)) (node (lf 12544308436063486623812) (lf 1026932871938080844) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065690684) (lf 1044959919126413348) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1253401) (lf 8926396500) (lf 1044956070567280672) (lf 1253401)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 12913288357932668993614) (lf 117655261069396) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3277079) (lf 1044959922079203408) (lf 3277079) (lf 3277079))) (node (node (lf 6509830173) (lf 837765192095219740) (lf 140750106329148) (lf 6509830173)) (node (lf 1630279) (lf 95665565597742) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 138546787516506) (lf 811083) (lf 811083)) (node (lf 3178833) (lf 990906276626694156) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598057) (lf 3383707) (lf 7674701299961603538964) (lf 598057)) (node (lf 12685025421) (lf 139646433181724) (lf 140751984640088) (lf 12685025421)) (node (lf 100949364644899552838074382) (lf 963872580610719802) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859763) (lf 1022407285433204758) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 1044956070164627482) (lf 9731956877)) (node (lf 11363716799950764785684) (lf 113260301844558) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415255) (lf 1035940071327137868) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902398014) (lf 1022435874480783408) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14564139161) (lf 8926462042) (lf 120958628446246) (lf 14564139161)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1035953265466703956) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 140754334580840) (lf 3309861) (lf 3309861))) (node (node (lf 12013854883) (lf 98961684070428) (lf 140751985377368) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 7896125296833490157620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1663147) (lf 1144052852273938528) (lf 1663147) (lf 1663147)) (node (lf 3277145) (lf 8559982882616152113166) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7379454317793767374980) (lf 112155286536197) (lf 5903651740395191353366) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 138546787516444) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 1026922976333479994) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 124806919045146) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 972878685319921696) (lf 10134659219)) (node (lf 4228276263) (lf 117658348355670) (lf 4228276263) (lf 4228276263)) (node (lf 66526426865737) (lf 113256140800078) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105596) (lf 15235514552) (lf 2105596) (lf 2105596))) (node (node (lf 102264984453258) (lf 1144039658134208517) (lf 855785096081817648) (lf 102264984453258)) (node (lf 139650796044462) (lf 95663552102446) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777095) (lf 117655797973078) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 1153003977374351372) (lf 3424567) (lf 3424567))) (node (node (lf 6912598055) (lf 1026922976333217820) (lf 1153035866433257532) (lf 6912598055)) (node (lf 14027399365) (lf 963869282075836468) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 1144052852273938544) (lf 7584211047) (lf 7584211047)) (node (lf 3514795) (lf 120958628249614) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 1153025967741452302) (lf 548869)) (node (lf 1035920284480454790) (lf 1144016568389681180) (lf 120958896291900) (lf 1035920284480454790)) (node (lf 15638143177) (lf 98963563380788) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 1022401787203895308) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 6040027143) (lf 8560036930209727168534) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 810743601041932334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 1144016568389943354) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991351) (lf 1022435873004388378) (lf 991351) (lf 991351))) (node (node (lf 12013723795) (lf 1135006071070359604) (lf 7010609512704666730528) (lf 12013723795)) (node (lf 11437512784544167936022) (lf 10604118106) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14564376776) (lf 8412679181188222074958) (lf 14564376776) (lf 14564376776)) (node (lf 3416479) (lf 17181728952) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 8053981189) (lf 140749837828144) (lf 33537051025429)) (node (lf 4228358177) (lf 1135002771931168814) (lf 4228358177) (lf 4228358177)) (node (lf 9076870067985174806694) (lf 117655261151318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 990876589812301836) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3482023) (lf 6936669407425293664276) (lf 1597579)) (node (lf 15637749925) (lf 113257214492700) (lf 1153035866970128452) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 1035926877187604532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510795824) (lf 1022401787338113038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758472331) (lf 139647037456412) (lf 6936696432321592819738) (lf 13758472331)) (node (lf 1450033) (lf 98966650617908) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1135009369001164858) (lf 6107619411) (lf 6107619411)) (node (lf 1024123) (lf 1044959918857977888) (lf 1024123) (lf 1024123))) (node (node (lf 98966046916740) (lf 112159112429644) (lf 1153030366995988512) (lf 98966046916740)) (node (lf 94905178124557991190806554) (lf 1144040759793533030) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913244364) (lf 1026933972792016974) (lf 16913244364) (lf 16913244364)) (node (lf 3244303) (lf 1044959921273897028) (lf 3244303) (lf 3244303))) (node (node (lf 105014032031887) (lf 10603888668) (lf 140752253747248) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 95665028595758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1049465172316979368) (lf 9372081014206750490710) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211591) (lf 891813890684928012) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3539321) (lf 855785094202769428) (lf 319495)) (node (lf 12550758563) (lf 1035945568885194780) (lf 8560262142076933308496) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 7896125300132025040954) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1022420479438716948) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 139648581017726) (lf 990895282449776666) (lf 1187857)) (node (lf 417811) (lf 963882481047224396) (lf 417811) (lf 417811)) (node (lf 52232775721031) (lf 1144026463994544204) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304224653501) (lf 1022425978204897318) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972893717) (lf 139646433132551) (lf 855785095276511268) (lf 5972893717)) (node (lf 68723570860085) (lf 9371756733043346669614) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457315920) (lf 126450683035732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277083) (lf 1044953869060997208) (lf 3277083) (lf 3277083))) (node (node (lf 88521290481808) (lf 95663551791132) (lf 1044939579503476798) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 1035953265466703968) (lf 1958125) (lf 1958125)) (node (lf 3162451) (lf 1044956069225103372) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1646727) (lf 3539327) (lf 990906277163565076) (lf 1646727)) (node (lf 15906152589) (lf 138546787385372) (lf 140753058463838) (lf 15906152589)) (node (lf 131405666967695) (lf 102262098264122) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131109) (lf 1022425977131155478) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 7969741125347505913888) (lf 11879456909)) (node (lf 103916265447589) (lf 10603987028) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 8486529206778466173004) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304358887615) (lf 140754334122032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738724379) (lf 125351037239303) (lf 990896382766727206) (lf 50031738724379)) (node (lf 1040447) (lf 918829989548884014) (lf 1040447) (lf 1040447)) (node (lf 107598678076771388835266596) (lf 126451891093588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 1152999579327774732) (lf 3309863) (lf 3309863))) (node (node (lf 10773348921001831055364) (lf 1035926877187244060) (lf 140753059119208) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 9298077846437966217268) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 1135032458745413732) (lf 7584194637) (lf 7584194637)) (node (lf 3440987) (lf 1153009475066789902) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 8560226076996030562318) (lf 286731)) (node (lf 2751782949) (lf 112156226453532) (lf 7674728344649111994430) (lf 2751782949)) (node (lf 6107553867) (lf 963869282746941492) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 1022413881831981068) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403045515) (lf 9060483100) (lf 120958628315158) (lf 10403045515)) (node (lf 97318524477583) (lf 95668115554350) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 102262635233338) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798679) (lf 1022407286104293408) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1144013269854748679) (lf 846764697184600096) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 10604118112) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 9298122896727891165262) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 1022431477239513148) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477261) (lf 138547391594608) (lf 990899681972748336) (lf 33537319477261)) (node (lf 175926021685296) (lf 8486466139891008454702) (lf 175926021685296) (lf 175926021685296)) (node (lf 66528037642343) (lf 8486529212276024311894) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 6936696424625011425292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 828750302298767380) (lf 7158066364012550996100)) (node (lf 1400875) (lf 117653516222492) (lf 1153049061109858372) (lf 1400875)) (node (lf 112713566560397) (lf 1144013269855109172) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 1022431474152505358) (lf 958563) (lf 958563))) (node (node (lf 43433863553039) (lf 102265185689658) (lf 720660609083113498) (lf 43433863553039)) (node (lf 7583703081) (lf 918836589168787514) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 927853679062138956) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 124806919127076) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 113258758094926) (lf 8560226086891635212320) (lf 118207768879251)) (node (lf 103916399583387) (lf 138549069316216) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001999) (lf 1144027563506401358) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 124809335324742) (lf 3195157) (lf 3195157))) (node (node (lf 855771900802187414) (lf 125354929586204) (lf 855787295641944124) (lf 855771900802187414)) (node (lf 97926681079912863791333380) (lf 8486529190285791756334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 8053850202) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 7674692288364302270476) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1044936278552674324) (lf 1368199)) (node (lf 11879669901) (lf 1144031961552699420) (lf 140752254009424) (lf 11879669901)) (node (lf 52232238784583) (lf 7896134307331279798330) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023651) (lf 1022435872601735188) (lf 2023651) (lf 2023651))) (node (node (lf 5435957263) (lf 918829990421299246) (lf 8560181047596826542106) (lf 5435957263)) (node (lf 12550824099) (lf 112160790216780) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 963882478497087564) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513900345131196) (lf 124805710594086) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393367) (lf 1144031962157006934) (lf 140748494979108) (lf 12416393367)) (node (lf 8389107741) (lf 7896044228741662457902) (lf 8389107741) (lf 8389107741)) (node (lf 827491) (lf 139646433181780) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 127558584336488) (lf 3244321) (lf 3244321))) (node (node (lf 10805772432) (lf 95665028186140) (lf 108863999950918) (lf 10805772432)) (node (lf 127007486173379) (lf 7896044232040197341236) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 126451354222688) (lf 1941675) (lf 1941675)) (node (lf 3539285) (lf 990873291411587086) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1646725) (lf 95666571690012) (lf 990910675210141716) (lf 1646725)) (node (lf 1062952877965000844) (lf 125352379449372) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 936862535504150670) (lf 963872581281824826) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566549) (lf 124804636852246) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027202705) (lf 918833285130780679) (lf 6936768493214165762080) (lf 14027202705)) (node (lf 134702591025301) (lf 138549069316180) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 112158240014412) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554302) (lf 104465953480766) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10404368996933625331722) (lf 9060679776) (lf 8560226090190170095654) (lf 10404368996933625331722)) (node (lf 69823216705583) (lf 927837186790375470) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 139646433362004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 6936642381429482881036) (lf 3309873) (lf 3309873))) (node (node (lf 12148088997) (lf 1144013269854748700) (lf 855787289602146364) (lf 12148088997)) (node (lf 5973352521) (lf 927840485325258804) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 1135033558256975974) (lf 16980484325) (lf 16980484325)) (node (lf 3162463) (lf 8560036925811680657422) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 140752253468686) (lf 1138821)) (node (lf 7046766629) (lf 1135019264605519900) (lf 972881979425620030) (lf 7046766629)) (node (lf 13758980291) (lf 9371909858729212428340) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 1022425976460066828) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624369291) (lf 8053293061) (lf 7674737329858134196246) (lf 13624369291)) (node (lf 96218744414351) (lf 837768497341087796) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912791199888) (lf 1026922977138868282) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114783959) (lf 1022420480244023328) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 102261024309253) (lf 7969849211738563002400) (lf 46732801187861)) (node (lf 34638710399003) (lf 1035953269224816740) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844702937114) (lf 113257751461966) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293449) (lf 1044959920737026108) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615255) (lf 1144052852273938437) (lf 7969930285327948841008) (lf 88521357615255)) (node (lf 175925887369248) (lf 9371909855430677545006) (lf 175925887369248) (lf 175925887369248)) (node (lf 66528037642341) (lf 1035945569556414550) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473729) (lf 720652912501719052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 3539315) (lf 990879888884105236) (lf 303109)) (node (lf 3959775267) (lf 126450682986524) (lf 1153035867104346182) (lf 3959775267)) (node (lf 130306960662733) (lf 9298194940028278063156) (lf 130306960662733) (lf 130306960662733)) (node (lf 974931) (lf 1022399588717477908) (lf 974931) (lf 974931))) (node (node (lf 113810124972175) (lf 117658348478550) (lf 990888685379911706) (lf 113810124972175)) (node (lf 11879702673) (lf 102265185370170) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369429) (lf 963882476215369804) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711436586065756268) (lf 1022435873675477028) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7895918115861830975622) (lf 8926265428) (lf 8560262115688654241824) (lf 7895918115861830975622)) (node (lf 9224227824150619963546) (lf 7527082325669036064814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 117654187327572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 1022435876628267088) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 138549069316124) (lf 120958897029180) (lf 1318945)) (node (lf 1026930679425286276) (lf 9371972905825460846638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 126451354222682) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 1153024868095590412) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335889) (lf 3506557) (lf 990895282047123476) (lf 335889)) (node (lf 12685025445) (lf 7516930076) (lf 1044956074325377112) (lf 12685025445)) (node (lf 100949364644900102929465414) (lf 8486430117691059191866) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056403) (lf 140752723279892) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 963865986829303854) (lf 1153035864151556122) (lf 3288604689)) (node (lf 29140480991253) (lf 113260301598798) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 112158239834188) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 1022424879364341808) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 7516930053) (lf 8560081975002093977638) (lf 14563877013)) (node (lf 16980091067) (lf 8486340039101441851438) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 8053850196) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 127558583386206) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 837768490630152220) (lf 140751448506448) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 837768494790950964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 138546787516512) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 675618015739559950) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384601) (lf 98965106622492) (lf 140752253517844) (lf 1384601)) (node (lf 26941189349391) (lf 126451891093532) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071970524325265550) (lf 9298122885732774887482) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852433461) (lf 1022407285701640218) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812127763) (lf 98964972716084) (lf 846777895753318432) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1026938373388664918) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1144026463994839116) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249059068) (lf 118759604641880) (lf 17249059068) (lf 17249059068))) (node (node (lf 86871821664394) (lf 125353252028516) (lf 140748629196838) (lf 86871821664394)) (node (lf 140200551866527) (lf 9298086850338686091310) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 117654187360342) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 666609716973174796) (lf 3522869) (lf 3522869))) (node (node (lf 1368103) (lf 963872580610506780) (lf 1153030368875036732) (lf 1368103)) (node (lf 14027399367) (lf 927840487338524724) (lf 14027399367) (lf 14027399367)) (node (lf 2072813) (lf 9372081023002843512934) (lf 2072813) (lf 2072813)) (node (lf 3440993) (lf 990888684574605326) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 828744804740546580) (lf 1204359)) (node (lf 12416524455) (lf 113255738097692) (lf 7674737355146901635140) (lf 12416524455)) (node (lf 927853687049044106) (lf 98964100300852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129722695729) (lf 124803965763596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9887580933094851559428) (lf 138547525812252) (lf 1153040261929697302) (lf 9887580933094851559428)) (node (lf 8781442908838841073806) (lf 98966650437684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1035930176393625658) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 1022431475360464928) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99516071190675) (lf 102263507845178) (lf 990899680899006496) (lf 99516071190675)) (node (lf 94905178124558541550665770) (lf 1144039660281905252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810636) (lf 113257214640206) (lf 1810636) (lf 1810636)) (node (lf 3244301) (lf 124809335259198) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282391) (lf 98966650126364) (lf 1153035865627951152) (lf 105014166282391)) (node (lf 13624713411) (lf 95665565417518) (lf 13624713411) (lf 13624713411)) (node (lf 108807456308923179341512744) (lf 1135024762163953750) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 990888684440387596) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 3424633) (lf 828759098391920660) (lf 1351813)) (node (lf 1532075) (lf 139646433132572) (lf 140750776680518) (lf 1532075)) (node (lf 130306960629901) (lf 1144013269855240244) (lf 130306960629901) (lf 130306960629901)) (node (lf 679987) (lf 1022408384810631188) (lf 679987) (lf 679987))) (node (node (lf 113811198828687) (lf 10604306544) (lf 120958628347930) (lf 113811198828687)) (node (lf 3959857203) (lf 102265185566778) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 1035940071327039564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 1022413883576811558) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910037) (lf 8926462036) (lf 140752253616160) (lf 1677910037)) (node (lf 4094124085) (lf 810743596478529582) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018385) (lf 117655797940308) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 140752723771472) (lf 3293463) (lf 3293463))) (node (node (lf 6509830169) (lf 918829986595848220) (lf 936853188446388286) (lf 6509830169)) (node (lf 47834058006599) (lf 1135002771931398190) (lf 47834058006599) (lf 47834058006599)) (node (lf 811051) (lf 139646433362010) (lf 811051) (lf 811051)) (node (lf 3211601) (lf 1153035863212032012) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 1153025968144105492) (lf 79791760605869320014184452)) (node (lf 15906349233) (lf 125351037239324) (lf 1153049062452035672) (lf 15906349233)) (node (lf 114912858300615) (lf 102260621869114) (lf 114912858300615) (lf 114912858300615)) (node (lf 1728691) (lf 1022408384944848918) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 1035923578652311559) (lf 140752253567002) (lf 10805715087)) (node (lf 11363716799950764670996) (lf 1135020366399242318) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 118211661586583) (lf 112157703012428) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544365527102) (lf 124809335144496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 9060679770) (lf 1044936279760633894) (lf 1269787)) (node (lf 516155) (lf 9371783754641110941742) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 125352379449428) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 5903597691702104670220) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 963869282075574300) (lf 14765457502) (lf 8338730055520019054755)) (node (lf 1646665) (lf 918833286070501428) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 9371981942711529554020) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3293529) (lf 6493974567954688507918) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1138699) (lf 112155286536199) (lf 828750302432985110) (lf 1138699)) (node (lf 34637770711055) (lf 139646433361948) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 1035930175722438714) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1022420479841370138) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 98963563118597) (lf 120958628397088) (lf 10403094675)) (node (lf 3422871575) (lf 1135024764445753430) (lf 3422871575) (lf 3422871575)) (node (lf 66526426865689) (lf 113257214541902) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 14765457531) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1144039658134208519) (lf 936849889374634032) (lf 18143888236565)) (node (lf 139650796044446) (lf 95663954755630) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 1135024762163773526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473719) (lf 5903651734897633214476) (lf 3473719) (lf 3473719))) (node (node (lf 88859811084653856798556166) (lf 1035930175722176540) (lf 990910677894496316) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 98962086985780) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 1144052852273938552) (lf 8523751535) (lf 8523751535)) (node (lf 3539297) (lf 140749837549582) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3506533) (lf 1153029266276384782) (lf 90119)) (node (lf 1035923583082487942) (lf 927853678659469340) (lf 140752253845564) (lf 1035923583082487942)) (node (lf 1663051) (lf 98964100251700) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1022405085738827788) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 9060433948) (lf 990888685111476246) (lf 10403029131)) (node (lf 105015240155307) (lf 837765198806204462) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 1026922976333529146) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 124809334964250) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1135006070465789959) (lf 7674692299359418548256) (lf 14161207443)) (node (lf 101716906541208) (lf 10604183642) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 8486466157483194499150) (lf 119311374549144) (lf 119311374549144)) (node (lf 3514795) (lf 17181376635) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025421) (lf 8926462064) (lf 1153024870511509552) (lf 33537051025421)) (node (lf 4228259873) (lf 1144009971320127534) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 117655798022230) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 1153006176397639692) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3506545) (lf 7674539170375017906196) (lf 1335443)) (node (lf 12416589993) (lf 113257751363612) (lf 1153040265016705092) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 98963563479092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488242360368) (lf 1022405085873045518) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758505101) (lf 95668115922990) (lf 7674566195271317061658) (lf 13758505101)) (node (lf 3288719401) (lf 98966650683444) (lf 3288719401) (lf 3288719401)) (node (lf 6107586627) (lf 1144016568390123578) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 140752723378208) (lf 1040507) (lf 1040507))) (node (node (lf 98966248267908) (lf 112159112495180) (lf 7969930276531855818784) (lf 98966248267908)) (node (lf 105016045559987) (lf 10604183664) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034775) (lf 1035941171509903438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 140752723673156) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 117658348077084) (lf 1044931877553291312) (lf 105014031999119)) (node (lf 1613893) (lf 95665565466670) (lf 1613893) (lf 1613893)) (node (lf 128108541313192) (lf 125351037239386) (lf 128108541313192) (lf 128108541313192)) (node (lf 3227975) (lf 120958628233228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3187075) (lf 882806691967041556) (lf 581639)) (node (lf 12550758539) (lf 117655261069340) (lf 1153040265822011472) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 918836585008037946) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1022424877485293588) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 139648581034110) (lf 1153024869035114522) (lf 1140973581)) (node (lf 12550840499) (lf 112160790020172) (lf 12550840499) (lf 12550840499)) (node (lf 65427317923927) (lf 963882476483821644) (lf 65427317923927) (lf 65427317923927)) (node (lf 141304224522429) (lf 1022431475763118118) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972959257) (lf 1035945570965700694) (lf 140749837729828) (lf 5972959257)) (node (lf 68723570860061) (lf 7527109347266800336942) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457315872) (lf 7516930132) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490077) (lf 140751984681048) (lf 3490077) (lf 3490077))) (node (node (lf 10805821592) (lf 95663954444316) (lf 140750240546878) (lf 10805821592)) (node (lf 98531217821735768226848774) (lf 7527109350565335220276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941731) (lf 125352379449440) (lf 1941731) (lf 1941731)) (node (lf 3391829) (lf 140752253452300) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1187973) (lf 102263507337223) (lf 936830092662407188) (lf 1187973)) (node (lf 846773498378748044) (lf 139646433230876) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 113813078204559) (lf 102262635135034) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 1022431474689376278) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 837768495663366196) (lf 8560036935707285307424) (lf 14026940557)) (node (lf 103916265447573) (lf 125354929586260) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 1026932873280389196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118619886) (lf 103366441852988) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50031738707987) (lf 126450683084807) (lf 855775194974240806) (lf 50031738707987)) (node (lf 8523341871) (lf 9371864819434403758126) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 1144040757645852756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326247) (lf 5682263784414951669772) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414891845003001860) (lf 98963563118620) (lf 7674701321951836094524) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9371864822732938641460) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 1144039658134372452) (lf 8389501029) (lf 8389501029)) (node (lf 3473755) (lf 6936723447322287325198) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 1153035863346249742) (lf 548875)) (node (lf 3288670247) (lf 112156629106716) (lf 891817186132803646) (lf 3288670247)) (node (lf 6107521091) (lf 963869283820683316) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 124806918930444) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 126452897726492) (lf 140749837615126) (lf 11476787339)) (node (lf 105015240155279) (lf 95668115734574) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912791199944) (lf 1135009369001033786) (lf 114912791199944) (lf 114912791199944)) (node (lf 974951) (lf 1022408385615937568) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 927843786745823290) (lf 8560136014899087638560) (lf 1220629)) (node (lf 12416516248) (lf 10604183648) (lf 12416516248) (lf 12416516248)) (node (lf 14564262040) (lf 9371909873022863589454) (lf 14564262040) (lf 14564262040)) (node (lf 3211529) (lf 1022435875286089788) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 139647037456496) (lf 1153029268558086192) (lf 33537050976269)) (node (lf 175926021685280) (lf 963865985285799982) (lf 175926021685280) (lf 175926021685280)) (node (lf 62129454243913) (lf 1026938370301657174) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375425) (lf 7674566187574735667212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3424627) (lf 6936696429023057936404) (lf 1089541)) (node (lf 3154468899) (lf 6040485916) (lf 7969930297422576746566) (lf 3154468899)) (node (lf 121509793849485) (lf 1026919678603984948) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 124809334865934) (lf 958547) (lf 958547))) (node (node (lf 9961448974183116652550) (lf 113260301967438) (lf 8560009910810986151962) (lf 9961448974183116652550)) (node (lf 7583703057) (lf 927843788423544890) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 7896134317226884448332) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 1022421580024102948) (lf 2089211) (lf 2089211))) (node (node (lf 118208171548823) (lf 113258758275150) (lf 1153035864554209312) (lf 118208171548823)) (node (lf 105015911276699) (lf 139648580960376) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 1135020364117508174) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 124807858077766) (lf 3227925) (lf 3227925))) (node (node (lf 855771900802187406) (lf 126454441230364) (lf 882808893406216252) (lf 855771900802187406)) (node (lf 125907840311491) (lf 1026916380069101614) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007725) (lf 138546787385434) (lf 1007725) (lf 1007725)) (node (lf 3375437) (lf 7969840193544191967244) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 3416479) (lf 140749837598740) (lf 1630343)) (node (lf 12684976293) (lf 6443188252) (lf 140751447769168) (lf 12684976293)) (node (lf 44535523106831) (lf 927843783860142138) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 124809334915092) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 95663149137925) (lf 990906277566218266) (lf 2214731789)) (node (lf 12550824083) (lf 1135019266887614540) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 9298122895628379537484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345000124) (lf 1044959919260631078) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563877015) (lf 6443188229) (lf 828759099599880230) (lf 14563877015)) (node (lf 68723570810909) (lf 837765194242801710) (lf 68723570810909) (lf 68723570810909)) (node (lf 843875) (lf 125351037239380) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 17181671523) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 95665565057052) (lf 972891881070067792) (lf 1335331)) (node (lf 127008023044291) (lf 837768492777685044) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 126451891093600) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 666610816484802574) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253521) (lf 98959536390149) (lf 972858889681436692) (lf 1253521)) (node (lf 1062952877562298508) (lf 1135032458745249820) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8781587041621250719886) (lf 8486466146488078221370) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566517) (lf 1044959918186889238) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 927840488210939956) (lf 7674638256163890004000) (lf 1204243)) (node (lf 6936804533563976614036) (lf 139648580960340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1135019264605814860) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443678910) (lf 124807321944126) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 102815008776339) (lf 139646903238752) (lf 1153035864956862502) (lf 102815008776339)) (node (lf 8523341871) (lf 927837187193028654) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 138546787582036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413))) (node (node (lf 15369314469) (lf 918836583665713180) (lf 1153025970828460092) (lf 15369314469)) (node (lf 7047094345) (lf 927840485727911988) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 1144040757645934694) (lf 15906676941) (lf 15906676941)) (node (lf 3318163) (lf 1153012773601722382) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 140747018584078) (lf 1204357)) (node (lf 7046832169) (lf 1144026463994478620) (lf 8560262132181328658494) (lf 7046832169)) (node (lf 13758980235) (lf 98962489688116) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 1022431474018287628) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 8926461980) (lf 891795195900248086) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 927840489888661556) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912791167120) (lf 1026922977675739194) (lf 114912791167120) (lf 114912791167120)) (node (lf 16577781975) (lf 1022421579755667488) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 102261024309255) (lf 990896382364074016) (lf 83417800140907063963435012)) (node (lf 33539064487963) (lf 125354929684580) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696388194831515674) (lf 1135020364117262414) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 140752723607612) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615247) (lf 1144052852743716988) (lf 990906279042613296) (lf 88521357615247)) (node (lf 1597507) (lf 95663954804782) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 1035945570093285462) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 8560009903114404757516) (lf 3522881) (lf 3522881)))) (node (node (node (lf 565253) (lf 3252619) (lf 720657310548230164) (lf 565253)) (node (lf 3959775243) (lf 7516880924) (lf 972886377472131142) (lf 3959775243)) (node (lf 121510062301325) (lf 9371981916323250487348) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 1022401787740766228) (lf 974899) (lf 974899))) (node (node (lf 113811198713999) (lf 10604306522) (lf 1153018271965249562) (lf 113811198713999)) (node (lf 97318457376912) (lf 1026922980225876026) (lf 97318457376912) (lf 97318457376912)) (node (lf 46734814781461) (lf 112156226519116) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347516) (lf 124809335046180) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 9060483156) (lf 1153040262600785952) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 7600869301964008489006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 1026938369496236116) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 124809335406672) (lf 3211543) (lf 3211543))) (node (node (lf 2214830105) (lf 139648580960284) (lf 103366441812028) (lf 2214830105)) (node (lf 1026932878448541828) (lf 1035923579323858990) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909387) (lf 1144040757645852762) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 1153029266142167052) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598033) (lf 3539325) (lf 846758100114833428) (lf 598033)) (node (lf 11879620749) (lf 8053800988) (lf 140752254074968) (lf 11879620749)) (node (lf 100949364581849158054887438) (lf 927843785336537146) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056371) (lf 1022401787874983958) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 95666437832750) (lf 990910675612794906) (lf 5436088337)) (node (lf 33538661720085) (lf 113260301647950) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1144026463994593356) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529118) (lf 1022425978875985968) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416458905) (lf 7516930055) (lf 1153018272770555942) (lf 12416458905)) (node (lf 16980091061) (lf 837765195719196718) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 138546787385428) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 17181728862) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 918833285130780700) (lf 120960776077400) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 9297996781644673400884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 138546787582048) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 1153003977508569102) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646745) (lf 102263507337244) (lf 140747421237268) (lf 1646745)) (node (lf 34637904994343) (lf 1135033558256893980) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 9371909862027747311674) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 1022408385213284378) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422740499) (lf 98965106933812) (lf 855785095008075808) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 1035945572643422294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 9372081008709192351820) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249059068) (lf 124809066774616) (lf 17249059068) (lf 17249059068))) (node (node (lf 102265185853586) (lf 1135032458745249797) (lf 1153049059096592422) (lf 102265185853586)) (node (lf 140200551768223) (lf 9371873826633658515502) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 1035945568885227606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 1153002877862707212) (lf 3359031) (lf 3359031))) (node (node (lf 3154452519) (lf 102260621656092) (lf 7969930291925018607676) (lf 3154452519)) (node (lf 14564270279) (lf 9298086853637220974644) (lf 14564270279) (lf 14564270279)) (node (lf 1941709) (lf 138546787582064) (lf 1941709) (lf 1941709)) (node (lf 3473761) (lf 1153018271159943182) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1153003977911222292) (lf 1335431)) (node (lf 15637749927) (lf 113256140750876) (lf 8560181070686570725444) (lf 15637749927)) (node (lf 1679437) (lf 1135006070466101300) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 1044959917515800588) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 139646432673797) (lf 140752253534230) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 98966650486836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107603027) (lf 1035930176930496570) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 1022435873407041568) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 1153029267484344352) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 126454441312358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2064605) (lf 113257751511118) (lf 2064605) (lf 2064605)) (node (lf 3260685) (lf 1044959920871243838) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282383) (lf 102265185058844) (lf 8560262124484747264048) (lf 105014166282383)) (node (lf 13624729795) (lf 1144009971320176686) (lf 13624729795) (lf 13624729795)) (node (lf 128108541542600) (lf 1144031961552912470) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227973) (lf 1153018271025725452) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3449251) (lf 990888684977258516) (lf 1613957)) (node (lf 1400971) (lf 117653784674332) (lf 1153049061244076102) (lf 1400971)) (node (lf 8707854109071898132676) (lf 1144013269855305780) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395718072385586) (lf 1022413882368851988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 10604290168) (lf 140749837647898) (lf 6420178585566483398790)) (node (lf 3557187619) (lf 1135009371282964538) (lf 3557187619) (lf 3557187619)) (node (lf 12544308434414017740820) (lf 112157702914124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224719069) (lf 124806919143462) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214797335) (lf 138547391594580) (lf 140748226543648) (lf 2214797335)) (node (lf 4094124061) (lf 810743596881182766) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 1144031961552699476) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 124809335472216) (lf 3326231) (lf 3326231))) (node (node (lf 6509830161) (lf 927837185984806940) (lf 972881985465417790) (lf 6509830161)) (node (lf 56630687948871) (lf 1144009971320356910) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007659) (lf 138546787582042) (lf 1007659) (lf 1007659)) (node (lf 3244369) (lf 990910674673270796) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 3441023) (lf 1153029266679037972) (lf 1187975)) (node (lf 15906250893) (lf 126450683084828) (lf 127558113624158) (lf 15906250893)) (node (lf 114912858300559) (lf 102261024522298) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056518695862450) (lf 1022413882503069718) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 95666438012974) (lf 140747823890458) (lf 11879456911)) (node (lf 101716973740181) (lf 1144027565653999694) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 112158239883340) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457101795695841518534718) (lf 124806381682736) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 32437539397651) (lf 139646433181701) (lf 140749837746214) (lf 32437539397651)) (node (lf 4228341807) (lf 918829987132964910) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1135032458745249876) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 6493893502061884063756) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 98962086723612) (lf 127558114279528) (lf 1351717)) (node (lf 4899528773) (lf 918833286473154612) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 125352379547748) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 7674566188674247294990) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1006739467) (lf 113258757996572) (lf 7969714098252183502870) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 138546787581980) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192783) (lf 102262098313274) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 1022421579353014298) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 98964972896308) (lf 101165807943712) (lf 12013707411)) (node (lf 4228177943) (lf 1144031963700510806) (lf 4228177943) (lf 4228177943)) (node (lf 103971162662587912732344344) (lf 1144027563506171982) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195139) (lf 12348842078) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 126452763590758) (lf 120958628528176) (lf 18143888236557)) (node (lf 1144019321196232862) (lf 1026916379263664174) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394278) (lf 1144031961552732246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 828747003226963980) (lf 3522871) (lf 3522871))) (node (node (lf 127005338427555) (lf 102262098051100) (lf 972880879913992252) (lf 127005338427555)) (node (lf 15638012101) (lf 98962489638964) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 1022395190134030348) (lf 7584211023) (lf 7584211023)) (node (lf 3375461) (lf 1153024868229808142) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea9d4c71b10921cda9d3c0430e6e04aa9d2c3a709754e8e29a85371a094e8602e81e50eaa1c3a389c05d0e261f6a9cfc2e706b14e7638888370f7d4e6e02482a28eaf20dc3ab539981c201ea9cbd26707191fa60ad807a82f31a2429a84a50a261fa43fd878910c60c842dc86de82ef05e40108176a72b49a433685b10d694e4e190878b0a314e4610981e2a71f08ec016538d81d6072c9c5c077092d4e260dd834d22154e1e16782cd26354cae357861726551e2e3c587990fd54e1635786930c1e1ba2940c6ab06d64a029c1c54925274a4c3f046dd8d5214ac1b086dca70303a40e55353a6a61ba23e8c83f0fa14dfe3cc878aa6fb1004271537b8efa203e412880ea5cf1aac1b592e6a6f30d94982485990b21e0436cc6a70db218dc18e53778fe6151a9bad29710954dce152829aa6e31aac1ae92e6a6df12942938510a6db1fc42a4536b8d621b343248330a6d3213c3f952eb8a9e4baa9b3c6870c061b5a9b2c0df01814d8e1df8574a6c31624311535f844e0c429aec413087d4d6e1ff807a8e83211c3a053598e2601729abc6b106e61bb29aac70b0dad4d4e3288330903317f436b45c39032170a974c6950dcd1f8e35286890db51c16382884c8e171aa442c885d0e161c1442587e325d216c435d53518d621b4c324823d066d4d3e12185dca69b1ac412183730c2e1bbc3288338a69702f423853498d62090c1b9861706621944377534790b61f829a2c6a70db94d0e039807703894d063f98548a67f182436e533d838e44fa99dc84d109e1e423fcc6a510b22174385870510961f8c99d47078e0e1fe299dc5150a2616c431786b4a43717f4983516786ca486a268c4ef09a114260fd836322cd141628280770a114ce635883750ddd13a6055847089c713a432784e2a66f182c353868b06de1b6299ac41b083200b2999c6a70d6a4bbc998c6a70d0e180c36c45798a9e15e2997c5570c220f4434b8584a65b104c97d532b86e61ba2994c21f043215a2993c5570ab6080a40ac70b102a170a992c7070fd14c8e2f593218a6e1a9c98f86b510961c2c3f0885925154c7e29b840d0c121a9c315862f0dae1254288531d909e1f8a98dc417082a00b298cc6d7092b12543f15317805205d298ac65f074702541d1810b00594c4e1aa85f504d14c4614582b6a61f16242bb530d901a217a985c5590ab600b2984c6890a721b5a3d9c8250f654c1e34586d6a60b17f4981c6a70d161b62980c62325ff2134427881ea5fb2c7c40e52fb8bee4b2297cc5fd25ef1a9c36c52f58aaa19dc2f68568a5e702f41218371053d4bc62aa85f125914bbe96e8858a5db1da4406c83f10190c2e18585c2a5d70efc2bc52e98d52144431786b8a5cf0b0418e52e58b661704312827508b14b8e11882c106491b5e35386d6a5c31f8442d87aea5bf1f8496ec85b10954b6e35386df25b60a123b5c8250ed54b6e3b5882510c14b66100861304091c4e40d8712a5af0e6c1ea42f9807a08640ea81f285df0bbc32482f8a5ab03a40e652d390921d2a080c10101fe197a968c2c7066144b6328865d09c1449e896913507de449a896c3f107da44b2967c03b02a601ea966c21b043209a2965c3f307ea10fa964c6b1047a1772963c611258b104c2ee52bd809a4af2961c04d043a01ea08fc0fd023d4b061bc861706f94afe07e8153023d4af6102802b07ad4aee8a0861f225d4ade01c92b6a573155c35786930cbd0c1e1728306a56f03f4175811ea56b02a42fb8268a5670c3c03b85a68eab21243aa52af84324aba000c00d0002078a958c15703954abe02681d504094ab614592ab809a086c1034007801e001c000805d07821c343d1c8470f451af6385884b0d794aa611e826f04d20cdc04380e501514a9e35685ed0cee1b32952d2a10d7a4a8e425870b0f0220ac18e85bd0c7d4a862d685b30c7e0c74417883f0f094a7e07d8124a53b01bc2834db5893a13bc26741c9839236d294dc1bb0a8d4a6630c8474a52f216c3c05295a5121512949c85b0fe11256382885c891f123c0398494a50b0f2c016527588f215220e4ca731bde0724385878f109649d40ae8165193a1ac435381bb252608f419b8355250a37b293acdef14e60724385878f24ea32740dd833f06c20e3a93acdef14e60724385884b252a49d46f652959bde29cc0e4870b0f1e06ec94983550a561a9c937835b2506217438287e30a26127c6b15293858e30cc1a48365071d4a4635883550bea1b320e4c52b10b21f84353868b0db61b5c1ad85b7039214540b28c9ca51f0b1c17b45678aaa159a946c739106e1c92945c6a70c12103436b86350a211e5e43283910e131c243cb5289963e1fc2943c6bb0b660c7293ac6a724ea1ae43368d62a50b0cec35c866f06a230ca941c6a725031a2c36d527f90ba1e0e4278782a4fb0af418e527b8612440a93cc4790a8949de1ff85a6a4eb0d3453952738d4e1f843f1870b0e0a212c42e86b50b561b5a0e4c6b10d4e1b5c0e485b70c1614545db815d04860ce2938c721108e1eea937c6b1047a0cc240bc4f90d3d0c2e427881686130c2c03a8308a4db13d4341926b8cd21a7a934c6a9093e1442933c78f163f216c42c41c98d160b344c086db0dae0d6c1b785f90c122c7c5db8d27048602f4151829f043608120e3c1c700de07222d0c39f07b5167e2cf80790b41) (ReplayFast.packedGroup 6 0x4ef62f593bd25be1ad2a04c7b90fcd4fe630a92e8a79f13e42a253bf81d607129dec4a5275b102c2885395881a14429c9c66709f21a6a9c8c3a90ac14dbe11485a6a6c7185437353538f6e4b963e884ce88db174423652e3a2e215cc91c52dd87360f5a96dc6fd0e054ad6278869aa567102c93452a980624efa950c6ab27254a2e30692e4a50f1ac4954527d8d4a4a928bbc6a5250d216e0249176909f0ad49fc41798d5605e2424c6a52729211e30592da907f00e495a45af8b5e4a8241ec68d26c520de3579352906b089c95948338a6e4a2a418c6b1279d1e060c5878090571aac93e482580864ef2411c2272759206e35392dc90131aa49b74801806a4e421b4c36925c50c1e111830686431aac19045618a9a158208bc033022d15d62a7857483cb00d40f241e7806a079a0f1c03503c50eb601b83ac875700dc1d540a18062028204ec0310139027e018809e814700c4051412b808604aa08dc033023502be02080ae8167010405941fd808a07f208cc03302310f0e02383c2878b011c1e243c1808e0f021e3c047078d1b6e35386da8aef153c2bb47c7909e1f1a3fdc84f10011c5642d87148f83216c404477790b61dda380c81b0e011d8e40d87628eb3206c3ac471f90361c7a393c81b0e4d1ea640d87c08f4f206c3d4479f906e1e7a3b0c8370ec11ce641b87388e5f20dc3974799906e1e9a3bfc7990efd1dd63cc87748fa71fec3e947cb8ff61f2a3dac7fb0f691d1e3fd87468b8720942e14813904a208a3efc83f10791dce41f87728f9320fc3e4478d8f1a1f7a3e1c78d0f851eb63c687ac8fdf1fbc409476d8fde1db23b2c7ef0ec91d6e3f7875a8dff212437f479d90921e72255c84709551bf642386fc8fdb211c3f6475d908e1d7231fc8350c7d1f16419863e8e2f20c431f4715905618fa255c7c50955017638b805c8e1f1c5402e470d8e1e0172381c70d00b9004e38180128e031c0400946ff8dfe004aa03c3a90bd219c4213809904de077c2b2530f8bf6153c987533f8d4e4cfa18ec6ab06390c963558324863f1aac18f43238d560c8a35ac6a50d691aee35286ba8dbf1a9c36f45158d52145228cc6a90a31144635485108a271aa428945178d52145a2b1c54d0ac515962a68564a5a7012c969536580924d929abc61726ad4ba635792e8a5b3013496c53298aaa4ca296bc04f25ad4c4e11e9312a5e7186497953098c124c22968c6b125a14afe01d92be823f00ec08f52b782a64ada100c04d0401080e0268202840b01341024209809a08221ebc04f07ad0f6e02783da87ab013c1ea43d3809e0f4a1ecc04f07b1168602785a08dd71abc37546e98d5e1ba2376c6af0dd91b9e35786e68ddf1abc3774207809a081a19cc6b106711b3e35686ce815300e405441dd8ab607721d2c5590749049601d8124824300ec09040c38092030a2c2c5570b094a7e01d929e826b012c09a4137809604da09cc04b027102fe02480be8183012406041238076048a099c04b0265049e01d81268ad315542b4456d8aaa15b22c1c5570b0516062ab85808aff155c2bf457d8aae15f20f9c03d03e50ece01f83b2876300fc1d843b7807e0eda1dac03f07690ee601f83b886631ac419843338d620cca19ac6b106690cde35883368ad715542b5456f8aaa15ba369c6ad0da51b4635686d08d9b1ab436646cb8d5a1b2a9fbc04927ed320e3528c82a7e71a949f95327809a4c9aa02c5a723551bf637e8012a2ef02fc04780910bb945be8bb861f22dd500e2c691e4a0f72f041558df6a0370f5c2ac83a10cbd3de67bc901b030641eaa00c5d7048e09149ffc65f27fb12b4257802ca7f7175c2ea809726154fde070845f27ed4fe611c80e101ce0a74957826aa7ef02440604c838d521aac64153f5962214ac58453f38d521a9c6e15169809e138a802d00504f245a29f8d0b702fe3e7a9f7c41b0176025a907c15903993e160be81891f09418620984709f9f419c7e7844f20c1400e8019213089e483a9f6c01b003a05d29f5cb11037626d235ec6a50d7948ee1df923aa6d3153c303868f27d521369b4884ca7d707ec2bb48598d4a21629f4c66b0bce1ade35286b6a7cf103493453e5830639ca933d267071d4f8e11893708d731a9435c527d846249f29f0c24b0bb94f7e81d8f99030642c296ec4a50a6a144a42cc6b725ba21623dcc8250f714f761b3836111953e3629a86d69f031e047c6818321491e060be81891f011af635e8780a7b7215c384838ca7b3134c32f53d7857a0b629ead37b27a70aec18053d1841a3b3a9e7c289051e0ce29dfc05d277e028a9e6d2970f1d4f2e0dd913e8fc31f8442d87f10a894b869708422900b209440253c98d5e1ac4147837e816301040584711906e1c4402e47518f8607043c68750a73b4e7402e4803900620fc42853c789b206c29e2c7d50e6b211c39a53c3901e1f9a9d6c157275920b6427882d0c7d4f06265892aa76707049d987388e5b212439653bfa75e1c3a9dec0f10255362e6c585270a5214ac6874d8ba77a348c2998d8aa77b14d429b8d02a777344429c8d74a77335fc2968d189a0314bc2988d00a5a7053c099471ba5a61c6a3bdc83f0ef520be41f882f0c7d1dc642787708fb320dc3ec53b78e921c864238720a76b07043ec93b3906e1d329d8c80f0f0d4ebe424871aa75b03a403d53ab81d6)) (q (ReplayFast.packedGroup 6 0x37cacbcf992b2e3f92ae5c2272205572607d8120ab8f03a415b95c580ea0732ae1d46b27f2504cadb91a9233a43cc29e95bf23415706071920eab7f05640e680730a1d4c062f19300ab6f56dcaded1a90a824672adbc1bf037606f4adb82b7044e56ee8f1854123a956e61f28710ab6f01cc03780e501be56dc9278fc9202e11fc240959780fe565c05855b78982150429f8fbd201e491c03f809d0e3a1c6439c87210162114c91a83d509b200a484d8825024241aaa02c2ab091e107cad99157008a07dcada91a10802125c03880c501d6038407390f31fee3e7c0de81bb00fe00c404f91a50e3a10c4388918f07d65012adac4ed0a7e43cc9c680eb033a125c1fa84e2ab6703b424b95b180f20adaad7d4e3267656b62f1866f06961ada96dc3ef0c3e0a04142822f0466033496d55ab90261e52ad4c5cb0bb609a2ad3c5f50cf21b4a21cc42908721772ad2c75d03f9568e084865eab4303c408c41d983b207ca10cc2190401567e08b800b0139567626c8136ab3703f4090559981e6060c08c5597ab2202825d5cbab0a6e2e5aacac0870151564e03f80b1013e56469d78722ab1f045ca98812aab1b0f442d3558b81ea05b409587390e85030604280db01811b6635595890b861e1c43086d8ab1318cc31d9587a5ee49fe93f831cab0b039c0545285a7fa555427081312509560e11081f2a6034c0435a552fa66a54baac0c2bb05b11fe629587f8aaff04fcab480f50e4a1ce4095535b807e4d6aabec4bb0f8e20eaabdc7df0d3955e60b28192aaef47fc8fb8541221155d629785351b4d55ce2d592f6aae31c5441c556f8d2255b6160927c8c6f18dc18e556b819603248775569810602c2ab3c0d7019a3f72ab2c4b913b5558e1f68f3aaac3054c17b555f851e0e029e4c0df051e4f2442d555d8eb61c3aaadc07700f20c3aaa8c0712aa15566038806f0621555e0a6830eaaab4ff427255538ca21974272555180de0c3aaa7c077061d4b761f992dcaa9b1f7c42f554b83a2078aaa4ce5305ae3aeaaa3d34525121522aa2c1f925b554fe11e953f2521550e0aa8126aa8308f419a553f8c920cdaa9ed2ef0d7554ee1678336aa734bbc35c553789de0454a9ac49d097954ce0a58138aa631cb439b552f8c221772a96c67906a60b1c36685cd066d54ae33a95298576549e08a82daaa4b11e46655523842a4d62a90c6630d71547e03782b6aa3b090c19c44278816109aa8dc115097d1f6e9ac87daaa33182c5d255178cfe1b6aa8ac15d066d20de1b988368fb71f6c28055138fea151a69dd5131a7613e46cd551389ea13bc6b45511a8020cc2a87c5eb0d7554360818134aa1718d42db8510aa130aec1815507867e29eaa82c6792a0717d4366550183be158aa7fc6110d2e0f442be54fd857620baa7dc5c1064953e63059344a9ef19b435c54f58cf21b32a79c5b30d6d53c611c829ea9df08e42ee54ed893e144aa75c61706e61bbaa74c3a90ac9539e0f882f6a9cb0b1ca0092d0a9c70d2c1c754e184420adaa6fc32b0cbd53761a69110a83f19eca0f54db8d6a4bbc36d54d984de10ec2b754d7a8020cdaa6ac41328db1844a3654d38b761442a68c0850059533e3058bb682f305940bc54cd8cc61ad2a22c66f2889532e34b8584a99307c417754c7829204caa62c1f10ad1530e9869368a6f71a3c0fd936926f60c02a60c54f0d1e20ba3fcc7f90db5091e1238334a97f161c2bf54bd83e215baa5dc34f297319bc35c54b78fbe1a7aa5ad2f1270e0cc2a59c6630cda35a2a58c715109552be03c80750a1d134624e84d0a95b176c13654ab894a127c69d54a985820c7aa53c14f027152963ba863ea947087410354a180e201d40e248378c2e090c41b549f80e60eca98ac6e50dc64c54964549da5be1452a4dc157061d52661a686baa92f01bc24c5495858e0bcaa49c32902ed524634a86ee84c7098c2ee548f829604caa46c1f1291717c42b7548980de143aa43c5ef076952162d886b4a90718642ee54818fbe1e12a3fc49d097551f634484ef0db64a242a3547b858e197aa3cc66d09de1ae44268546a73b1acc37d4487a73a121aa3bd32510c61b6aa3ac85d0e0a1ad2a39c5e70cd61ad2a38c2250add51be11e92d09093127c424546d87a211aaa35c6930c1e1b9a939d2730a2216c42db86b525de1b5aa31c675105d2126336884924e6144442e9462a8d313d42a354678b561b5aa32cb1f0a22518e2db86d6a8c3008c168545f8b0e0eec2be545da64a144aa2dc58709da1a6aa2cc70f0fde1672a2bd2ef0d6d51563e58854a8a71adca28d375063d513e307869307ee10142be544d905e1f94288544b843e0802a24c4b920ed511e98e8510a88b0d3c35b54438bda19dc36547c18f8220e2a20c243054550fe99287c4a83317b4a0c543d811a02faa1dc705107550e6111830ea86f0534099543582b61432a19c15b0a1d168e11585a2a86319942c5869ca85f08ac2d3537789de21249bb542d8fbe1f92a15c66309f2212441d869e84830a7c1508241040950a625284f124d2509e26787d10fc950960a98122a847090c19854218202048a9c8c5e92721507e0f882f0a83b4b7c35b4849a63a1c14424541b8e6a1c0aa0cc6770acd505e04680c0a82b102c40454138c2e4ba2a08c6170dd9503e9498546a81b1584403c4bb0f96201aa05c5eb0d69) (q (ReplayFast.packedGroup 6 0x3f0e20f925d22e2495c022843708623f0c91383eb25513d26038806f0a1a1e7a564c139060e01dc03c8ac92b6e44bc95d853d080a44da564c07900ee0c1c200879f861e0a2e3cf9102850f44dc262912482730c1c004946b027214b423f828700ee01e414595db15f60c3c57b858d23aa100c8f242878272112c004946b07b20a1c24b80ed01c2464c2298ff6850f04e423f919d246a114c80780df28060adc11391d482730c1c0048287083e120409c828b159244bc8ce853f248e547c2864ac996d62b22145c07300f20adc879919d0a7e10048d04139850e120418380092bb63d2403b8079061e04e4809840108060fd414591a10a7e43ca145c6170dda576ca35828b213a14fc881509da4ba427491c92e32b95404e897853f2bca491a7a4c2870902107c183800915922dac897853f0a0a491a5b5c0ed09312b26879919d0a7e126494e91a0850f0c1c00486af16d6565c2a0853f1e92185c37386ed0c9a2b24af3850d00de056caf1806f050e404c8ea55e7a342491c072828720252b2630b86e70c9a1bb4aed946b0d5e57948d0924705160a1c21c840307ea2b24971925cabcb576c03b81390c2e10041fb919d246a426ca0184cd08e62b4a7a4cf492bca01cc03c8401056e4672af2c50d00ea01bc15b95e3a34a4674aeec43709313d268d092471e92452aae8c0e7092d565e87980e52b2e44bc29e91372ba20adc03c95d980ea1432ae8d46b0c2e576c376828b21d25744aeac50d02b6440aae8c077080a0fdc09c9141224a420c2b995cb899a2bdaacbc0e51d4e51ac357914b0c2e576c376828b050e43a421c849908060fd42009141224a44dc2b984c515ed452e07286af056e56cc12680790c2a404e21c849896d70c1c5b580c5037e43cc7cc80c71fca500cae582b696d70c1c5b5914b2026565aa8fc0752a3d404e8a580090376150429f95d12026564c7de95d51f85404e80790132bab1004a1a55d19ffa564c7d5514b81be500c15b82271f56037ca0182b7044e0c1c8a592ab8376440a8a5c0df28060adc11383072206037ca0182b700f200240de85410a7e452c95554038c2e0a3c37652ab892e491c286815b23a9452e01880df28d61854376828f25560adc03c8075041608a411080a30a1a452c38e917124ba07443ab804503ca165c3884b6b860e0024879853f0a0a46825b2c15703990c1eaee8b6b16ca500ca35830700e601c407485a72baa576430f949b23a90c1e5b58b65280651ac18381cd00ea055c2d382b72bb2575430f91d496d70024af04b65a80600245b2815926fa01cc03c840503965744aed82b723512d965b5940300125774927925b0902571caea82ab16ca13d45b055ddabb6071a5b5d40300122dac13982ab2bc2571caea4b6ba806002428281c72bb65774101924f24b611fc5b584ef16d1577630a84132bb9418630a9060abc305649be95df80e60732aeec471033e1bb2aedc61706ee1bb2aecd2510a7a4972aebc5c50ba21112aead1a9234214f48ce5403801251ac1d0861526c61bb4320940306ee071aae2c5f729dd500e07595d50556500caeb84032b8a169aaebc0eb2bae4df40e6815723b5575e075807700f20fd420081cb061e48e492d819d171a133484e540381d6500c1838498a80703ac24584132806169c2cf8075044a17bc0e5856f033e4b7423a540381d65714a4d8b8d09ea13bc5c14b8d971a500c5c855d581d6571c9c6c1cd02ae46129bec1590a190e860758497060f01dc0e642038406149c2968b6c84072e242948b6a80134fe434a86eb0012080c9c680eb033a125c1fa937c8407002410182ab054a4ba42e985c50d2a1baca0993f928d6575c92783a1038e0dd4aea8529169e271419f91fb23aa055c18355d78012080c15586950dd6504c9fc847f2bab06d41ad81c7137e0dd45a4833f16da57360b2916fa952452694b8f658f1e0e3a1d0c26b01c6071c90781cd033a138c272807707420f52004c203055e0ab4155941328d600247b295cd037a06ecadd821d0456088c8b791492ba3493cae7c61f24c94526022854124a245240e889cb274300d42c785892741573695d822b22053d96004820328d63d94897913f257614f489b84050b4d3d9600482030556504c9fc81bb2b7657347b2924eab9b150429f92472b87056c18755b7861e56eaadac73510493d9623f89be91bb15048f1400984060abc15593f9091e107c414800911ba125c07080e71fca3e6438cc07f01421c6439080ae91bb0fd420084e32aae440a414c07900e2125a004c203071206ec0de93f9091e0abc15682ab054a4ba42e985c52826002424b83f50802138caab91e30f3f14fc8ed4009a8d601bc0738009105201fc7d58fb5060e09aa004c0e701c201cc20f8f650146405438e84310f3e401c2d3901907d64aa400488dd280b16241d6482981ce01cc20f8041015e1c9439193af01463f1c2188fb7006e1c441f585a71f95080e34a86eb28264fe4a358829091e56cc20f91a92b6a4684200849700e2031407580e101ce43cc7fb8f9f037601fc04f87190e4202c4057845323260f540158203280920a6a0993f928d656dcae188290906573a414d3f928261a54375946b2b6e570cae8835b25d217e4ae684810bca189441495d38e120e4aae8c47f2b9f571c89755cda826570ca3593f92b6e571cae582b701ca) (ReplayFast.packedGroup 6 0x1a247c654038b2a1a6a963c68b139e17f4acb86d710ba1c14a0189d110be1f7c36a86f906aa4a9c4e485950cfe271caec869b09f2270292dc557258d48ae915944924b54e3e9bf886525ed4d769628562a53b4b1434d442babb21be49ae86bf085626e4a62929d03be07c44e485e10ac62014ad2529d885626e4a6289c70d5a5764a5e89c90bc24a7423b847f090226fc4de84131382271427c849f271e110c1d3940ca71f104ca6295d910d621b405295d507764e3c4e586810bf6581e34d87c10ae94e3e30a85570d260f342ee9605271d575630a846aa53b52f44e485e1085626e4a62935d0d5a21ac43695a51026188431485b70bf217ec2ff82a5253a272c4df95a904d209c44de85570d2608ec11f84372c0a00b41e6846aa97b10ac4dc94c526ba52f4b0395a52baa204c2d585e50c4e26f4152843b04e1581e2b494bd07fe15544e386ad10d621b423f8481137e26f430a8413075e10ec2ee8271047608fc9b7802d0d265816165810105ed575621589b9298a4d74b0395a4a98b161c2ca94c488574d744e39605139258242c3858d0ace15a44e583a703be183c21589bd09021794aea87b32b4910ae1d389c72bb210ac4e089c525e213e424f89bb09760cf43e6877527ad5826b0289c9138e5764ad296090b6217944de89c1138a13e424f86a310764c743e38511097614a41d389bf0ade18540ef960aac1358144e495d90f66204cb0481df2c1a188431485b90b6e17e42fd85ff054a272c4df86932c1626f4212809904da08f44dd82bd067a4f5c3b79297063a0d6c377560b938e5764b05560d938e576423f8481137e26f430a960b88264bc44e089bb09f20cf435193d70ee220eab04c9c72bb215bc1d389c1138a13e424f957d0d45581e1d388130f66188431485b7054a108c138843b137958162ca85e12c0556964e395d92b494a763d98813084a18a404c929cac0715344e395d91382271427c86a9093e1a8c420883b107220143e38563097a0b543428714a6bb271caec86d30cee27044e484f90b2a178435188411076210c40288130f061c1c2b08563074e0ea40ef89bd2c060a9431186290bfe11dc9ae89beac071b4c33b89c913820ea44de83a70bc2569c4dc89c7262609a4ad489bb045a10fc15e833d063a11dc31483870a95580697b85b9063957fe3b987df105e0b6c25a869eabfb1a74afdc7df104157e608584b0abef1a5c2be55f58b2a188aa62d4c513910c6e2de831b10591c5e38b88050ac557ce2e18716abe3553497b55efab020aeca5255ed900a1f9aaf5c2bb0e2957a61d38422abcf4e54af2d32510aa1aeaaecd5d9139d578e9e6838cabb3199c4e055d58846102c4e255cb8bfa17942408620ab77161c1528622ab4b2104ad289c32b6f1a0c27a869eab4b1a54342869d0b0e16542c689c9139615a4307857f2652075410055978a562712aaec6850d39540632882f0a47348e4430528f858e4a3c1788153024153962f19498a8e307c42f88268a807178ca4c94028ff71fec40f5435aaf6217aa01c5e3299a273a9d0c5950ac64b1434e52e38b2a1582962c7fb10754af64029500a55b2c7c97b529d854a09c2932c27104da07a411f802ca4bb0d1c35d52399026188a913d2fd0dad45d61a086baa2e317c4a62514d8d6253928a5c66d0d6944960e48dcca1c7123c24c80e108e9041e0138021025a5552082c107020a197a84ec4130c325712809c3c11fcb1eb4394429b83fe184c14d4fc9829e136409a4fc381e2046a224c5c50ba2110a220c4490b96110221ec43d085e17723a8c0d70ea212127abc2cd048a0cda7a4c15102412e362b981fc959317c42b447678e9a07021e3c57303fa0f1c3d6876690030ed41d885ef25891e7e282850f00ea532c2d3476d8b9a176c2224597804e008c0bd40a38312028a239c0f302fa0462236c67b0add0fa63d6873e860f11b423942b18c1e1bba145c70f039f1db415841398a86496a004c00900f201dc09c830f23c500261838139227e00240e7924f0a86496c286815b23c5073e1838139227e06fc0dd81bd1eae0024a3586af039e46a45b580ed26de107c24b92650c2a104c37692ad22ea0a2c03a82210a1a453492d83f1042201147ab828704e64aa48a58fc88517571415b4287808a00d40e893a103fa1d743a987030b2e07920e7c307027244fc0df81bd001251ac15582ad23c60e24a17920924ca0c2416982e5229a00d41439175043a4af4102923d039e011c1f2955d10010a1e02281d110024e84ad2875282730c1c004946b02722b241458287225e4aec29e91372bb2169a143c009060e0a2c7538ac90d5e0a1c30b8f49092e126420995c4850f002409c82ab05162b24183946b050e18549b186ed0c8257541558287055a0abc7a484990826107c2258ea7226e44f421b843508623e6488f803107d22e34103879f21d204ec02292c90e061c341bc8721275e02cc0508fe5010206948584b8d971a51c42cf4b8da23e44dc15582a52282159c8818309044609c487182e70abe40ec25c8b7e850f0f6424b882900de169c286830f050e2e32145c009060e04e456485410a7e3f0c0dd81bd055e0ab4155946b0d5e3d2424b8499051618549b184130c9a57127e1d5bb286a491a145cf490932404c03a850d0516528ca178fc2a027081c2d38fc30a1a056c5c685271389)))) (q (q (ReplayFast.packedGroup 6 0x59d621b851cac7300cc01b8e469e3f173c2ea85d704da59d4076967f056e58fc78a83851e3e0a3c187847527151c7eb1a82eb05a6088cb2b963904ae59d4b4280d72cfe58fc7298f151c3e050c1c28f1f2aae39bc07881170e621c7c04e807f1c62037c14782b6acff59fc70881891c8959fe0c5967eaceb3a547528e391c0e063cb1f5639ac6a0bac11189652cae155c2ad82052c713b4eb4296832d0e155cb44963f03163b4c785861f0ae606ec6e656398b9e175423596392d2e5a14b419675031658fcb4456758aae3c547698f132cea3c2ab4bc5cf0baa11ac2ab8ea51d3a3a6c7478ea31d2259d630f9674ad27006c02f80a8acef58fc74556398b9e175423596771ca125962fa86452cae1b4c2eb963912ca5a4c134969585d658d2b49c5f52cae1914369963912ca5a460a9968d844e0c3ab2ecf3b0a863d0ab1cc04f0bae155c2ac83f507ae5774137826d007a088c07696392cba01eab41cec11d9e5a0c71e568b810a030a4b2c5570ab22594aad83d492cb17d4b2b85d70aae156c4b2967da59a08124b2c44b2cae59f4b468964acff06347004965854a15542ab89652d165a14b3f8e531e2a062c5318a5f14ba298434085fb28621784b47d5fb0c4559fe32d86452c7e5a3c722818d2cfe3802b47c3ef01ae00cc0a18189031605f47088ec11cfa039410895950e22107c3df8484ad1b5a2cb4285411eaa3944b418f12ad17196c3228e951d4a38e4b1f818f1c0e59fe12b82f7061159f62fa96570bae09b413482232cf9449eb3f96850a863c3cb418f429dc3449cb4283ef07da3d0a75ecebd1dc2083c7674ebd842e084475e56899dc20e2478a4965808a259476756879c8a0e2471f56859e1a3cec7259683831658fab3ec039009e173c2ea847101b60214985967b2a9e59f2b40cf411d3e3a8c29e8e9c9e833d0479a853f1e713d062a185411e8159fe72685431c9559f6027864d0aae15641eb810700f559ee0ad83f70a1d59e639d812aacef155c7298e4b1c7e38f430f8e492ceb11342b98d26ace739242658e34acdb01dcb3656719e6e59be30f8edc9b2f15542ab8d8d1b2e16546ca563f8aaa155cb1f566d80f20c42b35c151024d35966ae85891ac9595609593c509fd58feb1f96552cd316342ca8a68accf03f4092566582fe033c040809d0e371c6c0e056358aaa156cb1a565786ae0c24b2b5663a52e1dbab30c02101513a662af8e98acbf04fc095565d829a5962b2dc5550aae34e42c58d36acb3193432c84e4acaf3bec3638f04acab15542ab965394e6162c5355651816a11c2b27c1bb136159362aa85570b3d592e79b85431e7d592619185c10a2d591e112826aa81b17a41d4940cac8b3a6425c8e9eac87149cb20c4a50a254f562aa85590769168e2aa85570b463c1243ac68f06c64da40fd93d490e321c443a807a90db21ac436807aac6310c41fd83b2a9831294a604f23807658c275bcf231d6e157c7a6563f8aaa155cb1eca6d14f2162453a563b82a6049a4b4c5550aae279c4f2858913c5259e1fd80e70866126218fc85d0f060c7a4b2c5550aae25944b3858912d1577607395dcac73056c03d8227044609aab1bc0e7092158d611181f2a7771b546c593baac673cbc7a084cb1cd958c607e8087261558be03881ccac5b1fac9bf831eac57103428a562981da125ab13c6770da558969e68390ac4717f433f92f6a2e319ec8b856218a6a14ac636561b98d614bc63c4fd78086586c7eb47138e2613fa168c1db05a1587e2f88566ab3b053cace44df829e136426f561d87360ed226fc3f70a15137626e84df0cbd586e0228fef2c36555c7fe561b843a3ff2b0cc21d0409585e07d8149026d454613e91508b07086c1148582ac2b0b341228330a8971614a25857cac2715bc1128566ac2317bc1d7856eac1f17dc13752e38cca4b8ab06c04b009206cab04c0e9241d580e1b292832b4b52dc42f5429829e143a215c42b13994b1e3938744a4e70d4ca7a49d3894a4f3a4dec4a50d1249ca41ec54f107910ae4e289bd08564b1c4e98615137e14a44e3442b8856273a9e7c6b525be4e52949c615267149a63f093948857271c215849b258e274c4e089bd0c2a26fc23f939513974a4c9e749bd8856193c96395a513a510ae21589cb258e274c30786932b49266e38295ac885726f44e792691386271496389d30856580c3418533077e50a44e0442ba58e274c93489c3139e163421589d10bc6273c341960906ea266ab04c6512bb21a7411e883b06621c1419d86b6937b271496389d3080e102c20689bd137e1854b04864d25f5582e35a943b0d35582696389d3138a1034b01c9bf0c2a5692215c42b138a49a44e189c70a4e1294aec89cf0d0613d41aa92a7139217842ca869b10764c749d689bd0be61b34b018679137110ae1aa89cf0bea10aa934c9cf2c12272c2c685fb258e274c34a8685138a5764b0586ef0dd6171430a89bf081a1a74420883b101e204c98e85752c1a274493485e3089a1882b06c355085549a693489c0ac17273cb0489cb0b1a17ec96389d30d2a1a14aec835b06ea1a744208839101e1ddc2ba83bb09c213ac11e812925a60c0c167810305760cdc1a889b8ac134b1c4e986950c1e569699c899a850f08541435597abf61882a62c85310261882963d2c7138d52f61e8869709c151261b293309f1b) (ReplayFast.packedGroup 6 0x11a45ff85e11a9e5cd46ac8d550cd2589c1aa8c5f057a0cec33b86ad0aaa179465c85df0b660c743c292970ee61e3c9eb838d03be0a94155856f16fa185c11c95c5085a09aab9acd530bc6355c2f08d4f28865cce36a86f8ae630d7caf19698ae5f4dfc42b86b8ae5b059428a54f586ae53d2b95c5b10a295ca61b08165271e0c82b93c4950dbd5c962d585b32b0d5c8e202850e8fd3089c3f445818c261602b90c82d0ef20c02b8fc153024e0bb4b59571d87625bd41da5663867a598ab8dc04302821c42b8cc2110abe07440f2571788a202cab8ac5cb08e15c4e113951f061d5c4629e845109095c3e2e985db08e95c3607581ccae17039c21b9594ae1317142e98268812b03ac9074093812a024c2ee56e981ce5ba2b83c2c9005908660ea8218ad070e6cb41570581c21242b31c2bd2d32598c16d53ab82964eaaa3dc6b128f51ba630b83770dd15c0e1a593e9287650c2b80c2c905964cd2b7fc40908455bf61558622adf70fd41ea42a181921c941b380b285330a842e982988507180414156278bda589ab7cd2d10cf2173436956e58bee10faa43d487088948de42988050ac9025e052823f012d40468089243089e48dab61c3e707321134b6155a1827a56823ded6b1089a1ef2ad1c3b12dae0e7423542658e225b92128c26504a1042e08595a2adef01fcb7b562f80ea58bab7bc0c7013d5bd62f78568ade710e405456f1806e0f9c9ac56ef87ee01eab52c0832d495bb60bf803101ae04fc021870d275e596a3b3d5b90ecd1c6e38d809eadd71d2c0e056e9886602a2b73d3590e9e0702784c0e71e115b9639280b084e30564287426784ce1734138425184a21772b71c3e907895b860ac96a0adbf060cb5d56dd87fe0ed2b0fd61f03e55b6e21d80a8adb3038c05456d787360fcc1d856d587fa141ab5dc081013d1efe34a969c8f7b1efc3de8799275e5aecb69c3e107814ece09f93b302555b46115807aad9f03740e556cd8b9611d2a86c1952a195b2e03f96c9818e02c2b63c30f23755b1604280db01515b0e26683c0826b03ec0d38134ad8303ecace48c7a51a55a2462c8c7118a01eab5fc6150dd95af6200850cad77003c04f483f810e20fab5cc0fd2d1156e602395b8ad6f005c00e807aad6b005400d807aad67040409056b187c211342424d97a75e365a405c82d101615e2b57c2392a3d5ab6173942488e7050c23956ab85ce4afa044c08901161772b54c45101615a9e13e80aead4b113c05843c3873215cc1e1543d834a50f2b51c14f2a195a8601c80e300f5117e22f84650bb95a7e200849887570f7c1cc83c107561e743d2569d8c2a1bbab4cc33d06be20aab4bc6630d6d569e3458365272e4bda234c3572b4d119e23384690bb90a2614482930bb94e2e037938aad1305540905687841a07440f356858456088c2b4543f80de01cc28540f781ea03dca1f8516ad070fec21883b0acff020c0574f6785da58ea3c0c7811ece06047b656578cf219dc0f9563984d209bc07280a8aaff132c73740a3819e028aab2c08d26154f46064957ea4d3127c93451278092017c15182b695830d745604f239d5a3ba416b8e409e1f03247164ee1963e1b6a769c58d1ab533ae2c48cea9cc7398c9e88eba9b1f051c0a18e4c92d3036c04280be8e3f5a24b2b85d70bea1c7c4b4826f044209b24b4c5f50bae595c38f92cd041601d403880630ab2155432286d32d320ed4b268f0f036a5a6c2ab80872b2a3c8c985841f086e58e4081850f12d20884b4296831dc2449c06b80452d0e050c38887bf090a112c1ea8ed292d3193432c85570ab2363c27283d68e3f15642aa86452cae5a641da964d1e1e06d438f865b0ab625a4025804f00c2566c179850f03e6363a4b4c5f52cae1c7cab2964d1e1e59fc4b48ee903165a5aadad5b50e0559feb2b871f2c9a3c3cb3f8ee9031a383ab4dc03d007209bab4cd64d1e1e1c7cb2b80652d125a64b3f49698cb6191412b82f11dd25a5c7808ead05ae25a2b4ccee9031a062c70796979e463902ab2c5d70cb615542ad864504da09a47919564ad133c3c38f96572d123ba40c08e7aad13593438f967fac7e3c02b2dc0cf2c8b020404e55838aaa156cac155df82aa143aae4c0772bbd567e1fe83b4aacb0bcc0f955618aaa156471a4f2582925722787c71f0bea1914b2b86cd1e4a3c3aaa7c15103993c96749864d0b9e571c0e386f91e3f0ddc3774f0f8e3e17d4b2b85d704da3c3c749815101c60732787c5f50bae595c134871f0c8a196c2aa855b05e607cc0388075039a3a4a38fc71f0aae1554115954f0b493c2621b80a89cfb0c24ab0830e9cc708541088ea89c8b39140c581811c6d3916722817d1cf92596aa693308e3f17d4b2b85d712ca1c7a723c0cf01ae385a6cbc72d2b3d25960ab81cd01d2038c136471f8bea1914b2b86d30bae259438f826904de089c6cb8153061d38d621d83b69b2f196c2aa85590c8a0bdcb36831102b605346c7843b0765363e326865909ce155478f8e631c92394c71a8e471c9a38ec265855f1b2e36442c68d8e9cc71964322864d09ce196c17b8f251e2a3c2c7318f091e1e132c25c9549acb634f2792c18b2c7e3c947a195492ac93c7e32c86450c9a139c32d82f71d2a38e474d8e8d1cb2591474f84cb05ae2fea38fc9650bea1914b2b86d3044658d4175871f1e3e)) (q (ReplayFast.packedGroup 6 0xcf4bad580b86ee0ac2c04c68d105d4dce0fa937307194bb614092ed0aed044e3c2811326e15a3e2f085952d1e5d42a5fc76b10260a0431181f5297d601ea0d965eabc708c415595e3063960162a786812f215d9e1649766b003183c349857eafff13c425e55ef86ba0cf4c00838d055e4c0c15e86672ffd044e1ae833d30020e3415798050d0a4c0c15e86ab0cce16f418d863f2bde1de441d877502256016981833d057a199c1ae980129520e343c282af2fff1dcc3bd87df27ae044e16d81132ffd600e35587e50fd620bc9bf85bd06496006342833d057a1aac3c987912bfe1e0c2de9370abff199caff57ff8d0a557414393d2affb0ff41d857fb893e103428b576784765d9abfac1df27410e762aa85f1291a0e74bfa52c58cce0ea4ba792c525c55f262a686ab05825f22bfcc60f0afd5fde0fa857eafeb52348b883ff07615fce2098444abeb1784afa54e78cf6539abf8c8210fbe1a8aa7ec68529f95fbe1b183909f6341547d8818922155fb60c7910aafd72ca41558a92afd307d49e957e782a6566abf2c34915515f8e0c290a2afc308f41638351066d5f7e2c68874afbb0d44a3757db881a1462becc1fb2f355f5e32886ee9bc337842c58deca16b40fc85a81831f3954761b9951cafab153c34781fb2e415f4e24f97caafa342f487e817f1f4d5f3e16781252f9b0c2482153a18bc24e82be5c40b0a2d45ee3ef974e8153022405450f7a35a45ec1c490f6af931a14ab8974eaf8f58e4043826eaf870d24be1439d873a1772af6c6710bc2165424f83a9081657b42b057c5ae9e0e343848844abdb57b428b57c3822a410abe0c6010c455efe41d877105b557a6af48566a62f009498b456d873a0ec22b4c3712ef90fce2b4856d07e60e6c2f783b0af7b1a0c278869eaf77161c0ef8568af7343c481f817d21695ede85e90fd02fa412abdad04b217a060c7d357b386c62f121e7c04f079e00b2285c0790a153bf677e8ef90e295ec62c68ddcaf5f042c0ba51c9a3ae412c25c91c8af5b127c28b57ab84da5b14a7857a9809601240d857a787f2584abd2c06f01855e8e89692d309d55e869c3979f809a4e6ab09d6130b4e159abcec36315255e6e34085fb0b1a15dc3e0869caf331f7caae57978882111401f931aaf2b57ecaae579390765e46354849f10595e3e2b492770add5e362f882550ad215bc1ff936eaf170c3c17a534b8c324d2abc4c24306e20ce2a23cf8d094a14d4a23885caf0f1994ba7948129515e1640a881ca57b165433285e12472588c1528861257a09a2bc1c3f90b515e0618082810ed61df2bbfc1f5050154063209500aefb090c968577b855648e2bbcc66b2eee57ecba757778b2a586abbac1df2edd5dce3458b1f252e4bdcbb8c5b926e15dbe2f3866b0ac55db6432870910be1dec1c7813f0605586e300961aaed700f4035803b00d20c3c17757699cfa0bc2a3ac02d009e51d2bb3c1e903b95d9633f9760aec75d347ab57618b2a5d7ea1a9622aebb59b411585a8a47317f42f096230b2a48e2badc35d23595d661a0823127d25d5e9ba9370aeab162c9b4575386821adc425929706c21a2c9b885b928ad4d861559360aea319ccba7c5952ab95d36011802702e91e5e30582ab0f2e4d12ba5c6a70c1608c41b685c30f0e1f9c192863d0a2d57f6afe8622ae93008c11d9638a6d717d411e936aae8f0dbcba2d55d2a9a588aa2bd45725ed5cee2c493689da716547695729867e5ca2405c54f101503de25480f68f3f10143cf552f8aae54baa6bc6b129ad54463589510926b178c49a45df8bc6177aa6cc5ef29b11ef606987bca24f018c89356038cfe580a560c3651581579e29495e6878f0f941e3558d87f25632a3ec52f28f950063589400a037013c80d538f8d164e3ab98c33d2e615c4633d973aadfb01bcacd562187da5c42a3fc66d28fd586e2f196fca76703d49d954c7ac42586a083c069020d16fe07d94c6863716fc18d55898b6a56229bbc52726ed51d63079474a757012c9d556a5819a5a92ba1c0d101415aa606696a887870fac1e15593818e564a5c6c211171950c63409430adf30d4cb7c574182b25af204bc417012d04d60a48134ae7b1a54a75554b841a552a971c5e125c5596e0bf965a907b181441e553f86aa54faab5c0cd2ad5559e06c9566904b04f441243698d560da24ddc42b13755ce60a8959a9faf01047eb561d87e65872b45c0db2d155cd61fe93d485631a4c158548d8cf6523296bc3f325ad5c1e30c80bd05454e3e1b5938f25cd51d6349944aa6070cf4155973099730d2c15593db2b5924d6a3a93028c3b0b2cb8345dfa8ae4c0a0f7c937126a177c6a985e10bca178c6a78cb91aae19dc51897350c3a317c11e83552e725cec5ff834929b207bcb9e826d296a547c18897411f4152d611e861706e652d2ba0d5c72a3e43d4093973f8312410ab9ecd530bc2353c2ef85e51972178c6ab86772e6a187462f823d06aa53640f797392e762ffc51883490d5a155412b843b087a159c30786170b4e2df4b3682ab22f15cee0f8948d0876583ab9ccd530bc2353c2f18d570cee187462f97378df24a4230eca311a82059419f85b10b660d7419087850f124a5c3ef93250f1e145c31786351aa635541c6861d0d394f5e33493d6ae6b354c2f08d4f0bc6355cb13835518be0d746a985e31aae) (q (ReplayFast.packedGroup 6 0x1bec28e98b7217a13e44eb906d3056623427c86af141a277c24088070bca4c0c19e8a51138a19dc2f68617156e53bc3d88407274a108c41d83a70ee24f5c2b7506d89f2147460d8a55022a06ec836582b89f21474c15988d83766234c4b8bdcb11b06ecc46582b93ee28344038a51294b0d54b1349d793ae127c35484f90cce62fca5289e693af275c27c849f0cce0c24c5649d789f260ac4eb98bf83766242c4bc11520db60dcb1d8aa520d962461849837a3ae56fc87e49d7893e1aa427c8667294a275ac15c9cb093e13e4333848108161794c4b8527305606ec2a587f70fea1fcc3d987c9263a109425e81832fa560ae24f86a90cce60aca52c309294960ae4ea899d13ba62444ec54a59df262aa85ec51d294a6044af68a0f17be059408a8309217960463338a4f1b56305c19f930330522e5c3ba8845305e35d4c4d8b00abdb199caf68c2714c20d24c159828abdb127cc1b952982262782a52c51d2bda36ac53086a9093e309c1a4866706123be434282bb294a54a2af6c51d0df657b45078bdf3022311aaf6d5ed0df562f61aa926eabdb1474af68a4f182e31e4c08c11506920d54c0855ed86121aa424f8ef92bda62e2c5dd8ab13c162e63338bd113f257ac15d83490ede549aaf6c5f506120d5411e86d331721924a8a95ecb173589c8da8c2306922972c5bc51d316b11a437d5481a902622ac59d40f29d9619e3ba989b108a619ac58d1fd154a46d2c55d8ab3115272e23f8529139657a2c57c159039562b677c98a2b02f57ecbe05793ae461014c0b57518cce2f446439751057615343429792b14f629caae46998b0e16542c686991742308c6e282bb05560d8c300860f0afe07d4b9085bd2f0162aeaf58838b1530dcca1158a5b14a1a8cc53c8411072204cc5398a92bd71a14af558a98a9a16b4be08ba0b14f2cfc61185e12f8162962c385950b1a2e846118dc50d0a622c1b1860f107215fc3bb97e88aa313e424f866706ba0b04c518ab70b7a16ec3c287e5064a059e404816702d21542c51c6ab05821a14ab8988a8afb183c2be54ef8bea1c7ca7757c185565f02c50c6a3108220ec4228813263a1c243118627072616c4c4fc5410a21627633385950bc21a8c420883b100a1f1c2b184bd03be043c17b584fa3ee1b1c92053a787fa0ee28a4c35f067a4524b4c455388ee0c1a2a8c49f0cce0d741608685311620ec41c87c72f221ddcc2784bd0aa2154c1808303008a1bfc09e93a6b1371a5478f589990261fda319d5ef2bf618cac4ac5ed0add57be1559894900f13e433398270b2a201c402863510821a6a319c6ab04620aac3008625103e0c2c319869e82270cf4af78112b12f1f8495958958c021892c49c03f007a15babbec3732ef94e963338ab70d461ec49d2589186ea1efac47c6673115201e33383a9100e609aaf4c52927cd4e962c395e89e3f185c78f4ab78cce1f243ef86a30d3e161c31a93a50acd2ab65568abb258a2adac46c4f90cce12042a587f50fbe622e342869e954b59b4a194aa3954a2a14bec8aa2b1130aac300968e9b4f369c9628daaafff1274bff5661822a5982c3ac3092369607e27892b530ea12ea236c1f108da607ca73586d86820d74c3658878eea215ac42c34b069a27b2213c84b268e5f4c24f88510f92214c3d98426b01b13ec27e96e6884f60342135883a5be51ca952c3410d4a0d7416086912549620694b863a8ec70b043368762b0ff45c4538463b8b7a18ec18e4763893a1d8ac3ec363137561ee1b18b9eb0f3060c7c958778c3211c2c3ac587074e159ac39c24306e20cd2c37c2c72f1160c60ae97faaeaf5d5c35c527d8c1a170a3b1c69124f9166e94b9347093e0594c18415f8d0a0b0425093712aba61bcc17838f309a0c0caf18301046a166c0af81b702561d8c0fe5871809a013c2c247638ec61ceac37c68505820d74250982f071e0e3418182af276561b6342956cb0d7618cc34c8510d71619ec178d78b0c71a14c31586588161092c31c2bb2bfd6186163951cb0bf0574bf0585d82ba4d32c2dc5fb0b1a1a042bb58598be215aac2bd171156d61562f1914aa76f4edc0e0471b8102033c0bf871ab0a717bc2b3585181e6045ac27c033006e12fac26c58d0d021a72c25d17113f51eee242853b0fda1eeac24cb49169a53fc5aa584786ea0ac2c22c58d2c35610e1ad82b0b083059419f84a0b0135fdc14057d18a9e6022b30c309217a412c0ae966b024e0494be8806f2cc160fe0808124b07b0594190583b821e12f2190c35f04620c82c1cc4b9226160de19f816530421fac9bf84a186ba52a218dc33f0cce1a14160835d071a1e4c3c8877b0fbe1e0c181869f305e4dc4a5484fd046a08dc0af831b02561284380873a8f8b12ec3e587c4a7af077c9eb583582ca60843c58320a56b199c95a5833a63a1e0cc18c5170b820c82c17c6672f7960163339804b05b17fcc095649ac921dbac15d821268e1dbac14c2bd2a4d609e1d492e2b04b0cf49eb5823810e05eac10c1652fa559269a392972c91070e0cc81c2b03f0e9c08784bea56b1a0c95a581d81ae4ecac0dc10b02f5606603b981780ea16a2c0ac5e10b2a1882c09c47b0c411fee3fd8620b02346d4b1d9054b00752a4c0187850a2e16ec417580f8fbe603a85ed0bd2cce412ac07c5872ab95e0e2bf97830b0960360c184beaeb7) (ReplayFast.packedGroup 6 0x1a4ca2583d10a0929ae35486fb14d60d8c77698aa94d717cc38f86e506ea4b2420989a293731abc4ec89b92fb20d8cc45861508260aac30098a113ca21042ee85870d2615fc3b5822d2efd11b617e86fb08da293c60b9811022a0d244468c7888db0bf437d846d184e298408a834914be322c446c355047a5f3c184888c88db0bf423689c70aa1297e19f8165093e199c15e96493051271e333888b893e41b22a8c49f2a5111b617e87b10cce1bec23684f10aa213b42f986af0e3e29ac4e3823d11165a6c30b94ef06e65e84c5449c78612127c3548bd131720d24773488b8612199c11e888b022a0d24be7888da086599c19b488b847a5a6c47c8b3f181a5f6434a8c250c1e4b2420b938706620cdc1ba974d02ea040caaa455193f229044f0888d11161abc1aa8551138e185c5a994ee8aa308f41aa871f0d2a223444585f30d5e6224bec8a5d14be19dcb13860f29b24b240f58417270e4ffa236c6fb08da1bec2f986af061229ac2a88617047253bcb4d8ef9022a0d24821954323653be647c8bd116a74e1cc544a6b8612127c35486c706aa3be4c5c45518df615448728309093e1aa433398b123663b9c35f95430a0a62e48218695047a04540c498a5167e3e84a6c82ab04ae45e22a8c3090cce60dc3638551022a0d242bbd0432cd643d22a8d3d7167d11b624f86a90cce27e4446888b0be61abc38f8355047a0c24c5d854d0a9e3bd452e8a5f2c4e52d4307944f087a143ca8f826c85fb1bec3d885f30cce0bf427c85510aee29540dd846d18fe243e19f89c888db11b437d45778aa21bec2bb866709f2243c19f81bb13930d74848988a921f13e433386af0d0a0d74160988b108220ec41c88450e3e0d5c234876b0f061ddc38483030252243c4e2861704725c4421e960f2fea2942487c35d0c6708c41558369121e0a0c0ae81b5015606ac4d445778aa213e433386fb0be618cc0dd8576921f0aac1b183928aef17cc357871f06ae15dcc45884110861dac383854b08ee11fc6278615082642742ee8471169e08b405582ab06c60a0a319c6fb08da27da2a8c4f90cce18cc48789c90df619e42f9849f09f2199c2a898a30a9a29aa487c6fb0be618cc48781bb16a55006294940f2bd142464228c538e120e3a5a9c49f09f217cc35786670e3e0d5c2bb988b108220ec421880f263a1f1c38395e90976151c2a58c57074e149c23b8413213a52346388b57192a51b4baa8c9c921f1bec23689fe8c67243c37d84f90cf217cc333871f06ae11a431989c9867e05947be494f872a187c35146339396127c35786670c66427411c97112f922882319c94f093e13e433385513116628cbe489c9107616b42dd931d313e18ca4a7c49f0cce5f2427c866706ba1544c4590911391243e4a781bb0df6272c24f84f90cf217cc357871f06ae11a42bb8b530c2e427411c94ef1222243cb888415082e314c30e989c96a7127c35484f928020ae43338685311620ec3e3882d097615341d3948d16a55006333989d16a607c4a0f96851cf92d4e5a993d7b1160d8c848c2ab2ba621124a7c9cb0df642444a753a586ee5a728b0c3532ef942462f986af0e3e0d5c2bb909d13e1253e24f84f90df617cc33389bb0c020aac1ab857706c662842c3859530950bf637d87b105fa4584527894f1b552546527894f867e25444a785f30d5e0d74160831b2bc60a9438f835708d242445cb51618cce127c8b0906d14c1458624f86fb0cce12fe25f906d867e0594355868506ba0b04c014f7da90212823ddc093303512fe445888d2f9229741ab8469291a07c4b88843b075e08e411f82670c3a547cb46941e85fb1bec3d885f305fa11b463c42fd8df61ec42f982fd191611b61a985768747063c7be42fd8df61ec42f983a3316a1b1c17e84f120da31b48b084fb083e11b455a989b16a20d8c33384bf2f8a0e346438793301e45c225fc1b9093e199c0c581810f761f243ef84bf2e9e321c1d3948c8f77127c3f288212ff6145c28985b10f7657ba236c6fb0be60e8cc5a86c705fa41b434284f118da4584276846d0d2a0ae432e8ab5313613945a8812906c60c0c1c987770f1d11b637d85f3074662d436382fd20da13c46369161093e199c55a989b16a20d8c1c987930f921f7c236974f190d41b637d86c70be615da55bd55116c9275e1e7944a8aef19e4357871f28de5f8437186e506ea024cbd742fd8cf217cc33382fd156e1e4c3f286853116210441d880f20da45844eb838d191217ec2c6980505f615da8b0c5f30d5e0a941558b510e3e424630b8239087a09b2836c49f0cce1f1c25d83a7097a1aa40c28517291a16ec643882d0572627217ec2c7315241b487282c7093e1aa43338685311620ec98e87c7097a043c0be82f7292a145c1118219061e16ec0ad814d105a458417e9090a1cb127c333818b217b12f43e58843311541b683690bd0f261f7cc4750bd871e41fe1ad97dca0db0b1cc5482c7093e1aa43338685311620ec98e87c7097a043c0c282f7292a145c1118219061e526c2dd815b029a20b487282fd20fd275e55b879313ad2ade33387df156e1a8c2ca8c8693af610c1c643a38cf21abc333888b111a27e41a982c73152271c4eb84f114821a54a8894d728021b941ba974d2fb2297c2ab92b9074617724ebc2c7093e627452e8667311620ec3e3846c8f63))))) (q (q (q (ReplayFast.packedGroup 6 0x2e82532c34d067e323a52ed07524ae12e491448f194ca27e44788a4e921f044c28d86fb240d044eaff8ba50226199c487833b2ea60d94baf83490df24a9c530976514b95d7e0898ba52bfe243cba983650676199c37c8c27254e5d94611575797e22f42ba9cc2d190f0d24533490fabfe243c1aa8ba50612044cbab490fabfe2e94333890f0cfe0d94ba9951118f2127c6438c8aaeaf1be48dd575397a2305c160849f1df12ad655a8c2b06922992affcba50612044c37a8ee18a3e47825d2cee1022657fc5d256f5877659260fd85789deb14dc9f34ba59dea0d9477081130dea592428f8ba523c255445b2913d2dea481c0c5818120ea5f9c86e56f586520b9c86e817d20e959260898ef506ca3b843338ba514ca26ac1b8842b0c1624d453055ff8be6562277ac1131dea17cc77095898df249ca77ac11314ce3b8437a8ddb0a3e3bd2a6bc82f21cb4c74a694ee1921e43947704ef98d4e535a770c6671df2323c4fc834d1dc13be633f86672b12127c4788ef8ab130b041b08a4f1b5e0cfca3bd7252ea53b8635c884b163e4de4645490f8226324453389c71b6118ee24e863a91e3199c487488b8cfe23c4a638ee1107118ee44586ab0f0618ea9ffc53528ee206a5d2c6f527fd2e865d28595174155f630592f6aa73217497b552993f254444f052ada55a212aa8dc34d0d71321e33f85f30cce588cbb0975f10be321c2c387c90cee159c1d3951b13f1439608986f921c954461b0867f0d4e0af419e94d98b7a57fca5ac7852969535e2de863f105e4dfca5ac85f2c015206998980510b916f62de9588a8df1e2c28c542d871a0e3c10b82a93019503e6168a5f14cd4ffe28f9218a7af06c40d6808d01854e1e1a0833d18554d3e3058367069a54e497b4ad796262c0429b8ad6a677480c8f984b920b1028603f80c7014145e61fe850ea293139427184ad07a92a7eb4581aa911b1abc30b934e911720ecc1742fd991e31b424e82fc8d3316342a8c2ab260112fe03995b082271b543338113153e12fc2a8888d11161aa424f914906123c0cc5c935706aa4a449538641314a1a64c5351499856147c532906d822a4784b1d9074911736bc60b8c791116293a446cc271baa322c530888b822a0d244464551897e60444e384bf11161544c08488b984e36ac52f8a60897f2a7c36a8113097e222c83690e58be653d2836c51f191e47849ab8ba905565c4c8d24951a27a41d40c48fc69117375464585f324e512fe4458a9f0cce254424f84bf1df341b4532495191162a7c4a88dae9117199c6d5888b14c12a7e77c8a9f0d66147c36a811306262fc41ac92069df31acc28f86d50226199c0af8ef90bc61ad442887df21ca5d3caae858706a245c4903834d14b943962f186b510a21f7c4fc834d2e9e557490391e1190e161c17482e52de93be60af86b30a3e1b540898c8b14c23bd61a68eed86a2481a0afc3411dda214442588570ef61f7c94b87091dea199c1ae815e9deb199c4878daa953f0c2436a81130cce1a947818ef50bc63be424f86b510a21f7cc179091153e53f46064a9f8cce178c1848f031df21ad4428849f0d4a1a5454f90bd86ea1baa54fd4fd153d4246a7e8bd09df31a9460b8685057656b41a595ff10a13bd63528c270696618c4288eed8cce1ae25f8c33d067e27825a9d33b071d2cde18491e085fb1acc3338c6d09e20bf42bb4ab5869a0d2c4f04aa3847a0ce24e6c32d0bb926e634a989b29d62ad24a7c2312ead18ee31d882c921f127cc3648f78d2a4ce2478d82f18d923be333957d31151f362a6849f0d52199c34298a306ba0b0427887152e42362441c81f50d2a5574a1885870afe37422bbcc8f0d7212eea1d988a85fb199cc45883b0f8e1c1425d83a7291a0bf41a098a30a9a372217ecc8f28e6321a0f5c49f263a1c14be98517290a3382089c7b105fa11b408981bb0df6199c0f58577183604541a4888d18fe2c148a4982930ce2e6a2bbc1bb09f2199c2bb88f711ea1f34535890f179d15de27c8667022a0d242bb86350c7a5efc34f47cd83764f5c59e41eb8df61c7c0dd84f90be61abca0081eb11de2fcc84e87cc91df127c333811521791f363338bf316821854209836331164b2441c8bd3067e166a0f5c4f90376500424f86fb0e3e1abc2bb81eb213a2a5c47888ef313629ac5f58bc90a4e1f2e0b298b28aef06ec27c8667022a0d2425e87cd0f921f2c38487f51086253c2a541eb837613e437d830903d604541a498910d8e15da0f5c1bb138e13e437d85f30cce62444dc86c703d526e69eb8b3283d713e4a0086af0cce08f40f58375066219449498b3705625f645f841eb952e496c55141138df6199c4dc89df14aa221c44181eb138a29ac4fb8113093a26a4c4d8a3e83d7220c443871f0be61abc98189f706aa08f4c4497d914a2294c33b962729b2183c34981eb25924c6c9c3810b066d26e637d871f09f21abc4dc8b53139a427451295e928021f94b2787df313660bc5234b5393ce13e43338b5313fe5204b4c4b5393ce127c35484f90cce0c241b198ab1dda0dd44d849b98df61c7c35789cb1372185c84e94ef080e268cc4d8a1b101250b4c174a6b8d5e185ca77835516a526e64e5849f0df61c7c27c85f30cce0c244dc81130d521bec38f85f3137629ac4dd86af13e2185420997d9315617744fe8ef50476) (ReplayFast.packedGroup 6 0x127c24e877b2aba0c042c381f506ae2cf460d8c0b309a096460c553989f2044a93cc53124f154a61e884eaa9970f44a655515ac46295451286090a6e1b7aa88c68529b30b04a3bc36b28ed535e11c829c84b31a5c309857e8493092412c85dca9a7061c7cc47c58a9a0ea43e254b1845a521615294708aa70eec2a98624879f4ff498d83cf005932463338c90862f1c1447883170d7116b624f85aca9030a94bba8268a8bf1864a7752ad83e2523421d82669ddb184cafb46b5a5de51ca2d6ceed0b5a16d495686b4a8b7161c0fa97f88bbf17f42ef542d8c1e1a4cbfb540f825e143aa03c6672ffd4e1e2f186b4a51f0b1c17b80fd251d4c6698e849f0a2e16ecbc852e58a9a52c4a3952e390a252ea95ac50f09cd4a761b582c10cfe1aaca6c527d83f61e143bd8300a3e3127c24e8d74a2e71634bcc514d90a2212c417934729a542460979722926b17f449a48158462205283fc595253a4b8a836cf032bd53d3e1a992d10b9a49ca783c1fb30b53bb6352882d105e21744288a5e9bb716342ba4dcb8cfe20626e4c60b1b8b206c24a8f8c9b4f19e41a9914c99c3024c0bd4cdd8d521b5c42f94d710b933662ab859f1eb1324624e981e990f021cb6c4c2386da182c118958697e34d2c2ed829e974302ac15148158c1a102440a4b63881a49f259bc0bd03612b1e972885e955b174c1364a5faae61ad21e7c3cf075e0e9248bcb1f252e580248ad4ff28b652f22bcc6030af1243e29a8af291e34c7438294852f59222e23687e4906f16546e245778df64e12267c3470d7111b634184f1093a1f443ef84cf28be4ad2213c6c723610e7634a865e85fb1b1c85542dd807e00ec8e4415f8df61baa089c2bf0daa044c0af851d0df22cda0f5c3672af9057e0f582bf0daa057c08983530cf220da0f5c2bf0daa057c089851b0dea07ac1a88b3683d7044c28d82bf0daa1bd459b82fd05ba044c28d82bf0daa1bd47a7867f02be199c11e97dd2fc215dc1ad815d281607ac42e92f71622182c2b48ba885fb044c28d82bf0daa1bd40af8daf05fa3bb460b906d149d0bf61a68a4e85bb0afc36a86f50226146c0af8ce105ba481c1a882fd17bd0b761a68a0e857f057c089839d05ba0afc1a9851d14ce598461642bf857e0b746d886a9073a0cec0af81130cce146c37a8ddb1e9e502c428835130c630b216ec39d02be044c16e835308da147459b42dd873a0b74184846d1dc10ee6c318850873b0e744458427022614746168113190e0ee2445c39d084e0afc0af866708da4a9c1848f031e0e369c24f840b047a17d4a9f815d2fa61f9c3f288050f66501c487439d884e044c33c839d106f1474387c6f90d9d0e7621386790739109e089851b084e1c3c184846d23c11c3e37a8ddb185a0d2c9034577893e1aa4428884b105e4d1c15c95152fa5109e0af907f057e057c33384270aee376c2f586b510965f849a3815d2fa515de0af82c70226146cc5485770f6248648f083752aa25c4c95891a5071244f22bbc1130a3611b49034427857e199c6d785eb0d6a21443ef955d0b0e45c46d342bf857e044c67182dd17be11b428e82fda0da283a16ec35102bd0afe0898ce302be0afc5ef82dd08da20dc9538b6319b2622466e42dd97be146c670834b30e90afe0898ce302be044cbee8375158d057e17e8365084e057c63c82fd0aee222c5568bd10676044c6238917122a19fc33392f711e2217c43285370ee61f7c3848c510d3a1a7c1c6838f0b0e13f427d821701aa53fc387980d19121d6c08a948128620b7415f81e48aef109c1ab8576884f0bf41b2815f0aee044c63c82fd084e222c52f8aad8bfa322a52fcc47093e19fc353866725ee23c442f85370fbe314434e858729fe32242a7909091e34c6495946d98a3a589a2bbc15f0226311c17e8667191e17ac35a884b163e0d94b118c8a82bf0bf433f83612a22057c2bb86d90676297c60b849f11e254a252fc6d906ae057a478c165306a60cc2dc95388db30bf40af85772a220d8433f866711e2127c2058a5f254e17d43668679184615342f486d9167e08e495e8c268db31a9c118860b2e961b6418b95f294bf5ccc17e48f1aa22109c60b4577aa22044c5ef8357022654445ef84278cf25ccca8142fd85fa109c6d88c910aee0d5ca0745778226338c37c92a71b960ea42fa86cd0cf230b419e85768773338cb1391b51b9659b41d483b923e1109e23688f118f21aa424f842706123c0cc5c48f1884e6044af688f093734c0c5b14427884e0d5c17e48f182262f7c52f8a0e884f0bf423692a7084e19e44788c792ea2322a478c67911e1243ea7e8c2291e311b4089851d17e2481a3e6d325256515de8dd91f32cda0ee2213c2fd073b11b4089851d0d9d0bf60898667073a0cec17e8ce31b6232446ed86b910964d1cc108a6685fb0d6419d81130a36199c37d815f122a245c6478c79188e0bf42bb86b90bd64784428885705ce1f7c38490752aba26e425c8b51084e0d8ca16415f82be36bc4e388f0873b044c28d839d19221bd46ed8341240d0e76089851b073a0c248da938717a20d2c647439d8226146c48787b12bfe48641ce837923c25c4c8d28389227a526c0cf822b043a40549319171174245ca1cec6af0226185c11c839d06ee2ab41a08daf0f9a3722affc383070a469489e91e1174b089ca4d4ba184f2)) (q (ReplayFast.packedGroup 6 0x5dee29e91b09f173e840c08f8aaeeb1c043a2816aa907090ca41576d894a14cc9ca575f82ca58ae294962aaea7440cb99d0f50d8e43f2b90c6f92a2115d626484cb0a3216dc2ba571786ba000c07b8a3d067e35640dd838f0f221e0c2558d4cadff161caf654f3868253cab10c4c3060557ee20585c2ab2f1294952558f8cc6622c41d94f38f061c14a799370ab170d04ba7943b27d133662aa8cd8899f19b4267557383125fb2ab8c3672ef554560669620a9df0334b8b49bd8a5626f2083c061020d15e63438578a9d31a5437554cb8cda502aa44c6ad29dd4e463389390a6d70d549b552db8c024b6a98ac6b12629514633294349bc7162c6f145e98bd227229d8d3e327623c1a93ec2c124fa4f8a248c401092115f6349857c8a17056c285830c87e708641f953758312564a98cd31d101132463e487df19214a062f698929efb16544aa49c9875227227a3c06f09213be6039948899d302f494c49c988f25bfa4e3c595280657ec4aa459d8bf616342ce4957a6ea4f8a4aac5ff08fe18823ffc5fb0c411fbe342858d1e0e18ee3e093928c670e9c2c394188b7b2c8c2c68b288b3b565c9c944a3a68e57a215fc54d2ae2500a11ac0f12b1d059e118831c81ef059c08980f706ba5954422870910861c1c4208813046a0cfc19e84f90b7a287452a85ff08fe152c1c486250c4e17842c3917114a108de2ff847f3029059e0018167057d08d6333868505821aac11a81130df613e4b2a816701ee20ec1a0823727f214147a3882d093a35f211bc11301ee08d4001823686370d04a2886b8846f0cfc1a08a82846b000c08984f902ce03dc19d833d046a08dc9fc850523b654141844237aa22308211ac6f905821a141ae81132caa20ec420878302ce03dc19f88390eee0c0c09488450e121dac35687b114aa1c7c84e8633138903de0b382c10d0a0d74b2a88390eee0c0c41d878309f2199c07b89c91efa0c7409f81bb046e562a0b3d65510764c7427c86670d0a0b04bc893190b76059a07bc6670c75000ea6595150cce08d4356836b0d0a000c97b85b50b6e16ac0f593312502588c16086ab0636271c24f97910a6a1c54c5197210ef220ec3ff84fb09fa0c0caae80f70b0e0844095873d0fde1d6c2ce94e9148e53fc6748bb70e3e427218dd4cb0cce0dac00196230d0a0b044aa895714aa0cfc18d94b52ee63be43bd87df0f1e128c24e83030602622c1c7820f09f655caa8ad4cb06d61a1400192f70c12588c68989c72a2954a634b9528a9970dac00192812c46351c2958d528bf333e42958cfa846b08d4b99866706d61a1400192f70c1217e42da93312502588c695836b05821aac6dd8ded093e14d4b9094cb1b395cce11a800306d6588c6b554b19b7614ac6ea40059aae14ac6a54003800a000c2fa94b10cc25ccc366557381aa55caa58c85f29625d2e3ef95bbacaa044aa58c85d0f06217c3ef836b2aba161ca5891712b7612ac519974f146d56ee6a1974f1a8d53d62fa973329e952c6a54800306125ccc8dd54a9867e0cf44ed52e78df24a9a41ecd4109ea34ca16cc33d05b116f62de89df12ee305a2dec33f067a277a002c005046b0d0441e4005a5ce001433286671abd001642f87df0ef60dac160868506024b9ca5888650e120cfc1c781bb071a0354107830310ba1e0ca5480f52eda16f4255974b05a656ec43088050d565574c45882f0b0e0fc42618005096608d2a58ca6f0cca52c2973d74b10be1f7c001917125ce161c19f955d0cce28ea255c33f095552c6ba78a7aa5cf2194384885d0f060dac97394b107195d4611d8200ae97000c36a83092cc21bcc8dd5661867e0cf44f554fb8f064c74a7d56558cce13e4c4548178d0a357c33388168c7318e49d6560188fe1892affc4810bca1892afbc5fd0c4133be23f8ceea4eb14c493a4a5f907620e43828b1f14bd57ce0a09654ab7701140218304a8e345c4add9470a9f753ec28c55ed8cd25572a01c6652805561e3ef94b4a8bf1ab4a2f54cb83ea532aabec2392f5554462fa94f4a863044c6a942db8c320b6a9c7c61929e11d6e0e8875aa53b13d42a248fd87e21c4212cd37f10ca1e2499284a50a6a1b7c2db85188007000c12c833b06d620f46b5962310ba1e0ca548a3b02ca352a41ec6850cc653623eec52b27591d762c6883c80070d5c001866904b20cec1b58c0513b6588c42e8783295205945fe44ab82ca52a216dc0bd0539000e19d836b05821a14a5a87df0ef61dcc61180032aba0b6c16c875d0d3e0c0c180821101e204f40e884f5253a04aa001c35706d60b0419d97730f1e0e341c780d50d0a52d43bd83010fbe622c18181411df2130c021955d04220fc461182590daa0c24001853f0df2478a001c4ff0e261f7400188fd0eca61340fe400589fe1c4c3ea800509554a7639e875b8eca1d6c0fe943103c925de0dd838e8ebb0cec342836b05823be4a5a87df0ef61dcc12c955d05b61a7c18180f1027a0fc426196548acb0594be5425986760dac34282c10cce0964bb98ef9296a4a743ff878f10721dec1c7838d31165574181813f01aa13ec2598587046b0b04342836b296a1dec18180430602083cb928c232a221594381828b0eba17f4c26938f046a07f22b2c035120615948b88976aae7010c09f8955300d0966333833b06d61a1416097731df2308ca5a929d1072) (q (ReplayFast.packedGroup 6 0xc5c36a86f10cf625ec2cf8df10b12147c931497b8c22133c33c8dd70a5637dc18b85e11ade127c32286430c8242746fb85fd178241ec1b3934510c221743b58813263a5f0428885870b826022484c36512691d8e4258b1f26f1166e2fe9344899f166c3b184cf15b619e432086fb26c51d8e2678b07099e24242cd87631522185c33c86410df61b9a3b1caeb062e179c3b194730462212c55e934730625f82484c4cf0cf22cb240bcc892815166e59784cf899e19e46fe881717864fcc6548341062e4fa4425835d150235c42cd8dc0902f133c6fc86791bfa0c5c484881719512426155834106be4f6c9f44817899e37e415586791bfa1984bee835b1502546c42b870912111d8e352854d16c6214ca3944cf862e19e433086410df6133c9b187631a5235a46fb8dd30a52127c2f393ce8ec7190437483170cf219840048dd7174e180415593010b1251ac6e744cf8df636e40048dac879b0f34a2543178cf60c5c40b84cf069a29b2267c4cf0cf60c5c40b86790c8225ec3b188531026371c37d8ddf2656178c5d895ef08fe34949498b1892f719ec18b88170cc2379c1b285df1bbd133e18b88170cf6198464b8341099e379c34594d8899f19ec18b8817192e35742678a6c8ec7205c33086b8899f0d041ae84cf0ec6212c6c8929716324f8cc4d8bb0862f205c33d86610c820c5c4bd8b7f0d0a0d8c52f8d6115ce318416094f3068249f43bc883b1ab60c04a2d955c95cf0c5c33d8a5f1ac25f741ba8ae694bf0c5c33d897b16fe205c3428661269e28ca4bed2df2a3525ee33d831715ce0c5c33d864112f63c7c6b0497b80064fcc6304317862e044c33f8a5e922b1984323891489fb53fca5e90912a5112ee33c86fa862f12ec18b867909f71beca3544bb8cf6326c25d835b12f625f418b8571102e198458e8371176a29c4a8d834d10a2215c3ef87092aba622c1c684fb09fa0aac15482a728b12c7633d8b1c91e308640f697828d335f4c96f94ca897719eca1d43179abe205c33d8661097619fc34c81eb10ba29a4528831711e2617c4fd46999abe12ec33f88170cc24d3a25dc6990cf6357c6ee8681102e19848368853101e12ec27684f11b26181c32386412dea138225dc6610cf6205c34c84bb20d932561e584ea862f0db434085ad26620c5c42e4b178ba61bba34cc6790df619046af867b0cc251b434c97d9162d1a666af86410cf6205ca3686070cc242f434c8c94a8db2c5407b90bd1571357e6af8112a8775f7464d4de981ee27ea6afcd5f1bd2198440b86810cf6297cb2a883b0e0a41b6a8d8a7094bf205c330965506ca297a6f4c8170cf6377433f88491b65357e6af8de590a21f7cb2a4d5f8cc2205c35c83411abe546c4dd4d5f8cf6205c33086b906820cec32498a92a3627ea64cc6810bc61634b054c9581ee325240bc67b0cf22c6c33d8679102e37a46f28d5f0c82057c1ba906c902f19ec33c8de51abe044c33f8c99176607ac42f87df102d326633d8679163619ec33c8de51abe1b5407b8c9906e215a437a82e9286b0d948e353f386e25f728d7c6090a6e1b5a40dc5352e4e206a836c0f719313b4e33f94351b95326e07b8c9a9acb3b4c6b24f8b9ad635bc2ca8d5e9dd7214c409961a993f03dc4fb4c89a5fe57ba63ec4032da12ae64228ab898df102ca234c638cd21a72422c845191127f627a926a908b31f44228c6f18c6327cb2a940713f93b9e2978689103132862528533279d3276382947298ab10343049446986319fc36b48498a562122486c2bb0cea20b2422cc63121a2114644868b06ca4bdc42f87df2caa327a432d5d310c921164228ca097e3100418340e9817a186407580e917e12d569bc834d2a792d4e38286ba955712bc0bd4845908a327434a969d18aa322423f89fd18fa06ec29485490fe64c74af48c62908b21146444909869a0e32422d89b06b632745aa82ab193e318cb2a88450e1224241c9490d993a17f43008ca131362d52484c1bb13f902be03f80ae91df037c15b47ef87fa00fc02480df0fd11dd68d090410972463a3b8c6690ee61f7cac097bb2bd91dbe0a8811e8db30e1c8e343b996a64fa2088d71702220ee436c835517b11b661dc811106765c5c1aa82bb0cce2814a938775108a56ea2c9d43b2a350ee633383b9188227b4a8d974b10a10ee61dc82bb02221bd419d866706121aa424f86d91506164c836876e8db31aa43338f0330d50ee637a811106760c243338dc314b64fcca8d8f030771044608886f5061246ec36c834b06922a0a36cc111310a3102088c1130fde18f43b88111083e13e447783a90db230c23f7c7710222107c33383090d0a044cb2a88391842147424f8efc8ee3044420f86670d0a0aec089965510761dc42c986d914e2153448445938692549a088c3090222164c089965510760aec34287ee92135e4452d47ef8cce296cbc886f91e05164e4f681118cce0c247738be71212243408981bb09f25954420883b10862114407931d0f8e1c1c384854b08ee308424f95e9280e23bc25e8bf9182a2aac1f3811108264d2ca368b45186e0d8c3f793690b260e4c15484869dcf199c1a482bb022a46d477590431dce549caa1966b024e0494b33876f236643d4037813b004242e4af584f90e3612cc7c596db235d501e29384f11076210c98e87c70e0e53b4a03817d0a8d) (ReplayFast.packedGroup 6 0x6c2246c48d2ca113c66c593b887e70014035803d007601a4bc54317800a0bc4b8f82f685f7150490841d38d26183c0e9857c83c756ac1c841d387e615fa002c661062e0bec0f181d30d0613c40029473296e2142002c2fb000a0c5c33d86790aa2165427d8de08aa30bec0e981e309e21a0c2a88005062e19e433086410d36210440986fb16521784be08a93265603dc55f4551862e0bec0e981e30aa219844e497bc8aa30bec0e98551022518ee28f92528b87149c2968d168aa30bec0f1868303a613c400283170cf2198432086fb26c61ba431d8d2b0aa236ec2e185290c1e222a31dc5e10b2a271ca01981716e9170e69595e91b7515466f688451a55078e0e982fb062e044c5e181e289771a142c5863b2ea9078e00281e305f60c5c33d86790cc212eca3585511bda3784aae87c12ea9154617d868503c60c5c33085e10b2a32aa0f1c4bb03c6074c00282fb0c8215445c7932b01ee31c22a8c00503a60bec320941301ee2d5c85e8a8e88fb03dc55941e383c60bec0e980050cf2190437d847d282603dc54990bd16b511f65c9932b01ee31d2176c3412b1d0abe37d800883a70bb40e9881518b9074e17d8ae7062e179c1768661170a0d04b4b88510fbe5d3c00281d30c823c7c57441d395620bec573831705da0b4c33081d31696183463285950aa1074e2f386a50a9a0d04b4b885314be2e042a686a50bce0d04b4b885314be234c46788550e8e204c402840d0b2a17fc174976f0c4618842e18b5f03be0a9415782ad03a611f411685f704d61d5404c870d138206dcabc4ab195ce0bb400282fb062e190440a8ab118964e945a5977918c92056573800505f60c5c3308641102a3c7cac58ae8902b179cbac8b8106822054b4b4b8598ca16545df4ae78cf22b9c5c282fb062e19ec33086851ad63e2c2f08cab85561804afe4ae78cf219040028f1f15d9211634183bf0c0a35ba1dcc34d03760ee240ad17b10a10bb6176800515d21ad61ba97dc85db0bec18b86610bc2165417697952f810bb60f180050cf21904a758b8483c70bec18b8595108900160f18005147a19e46b986b505f60c5c330834d15ce4fa2174c5ff1a5d084e355881483c70ba4002867916620c5c176947283a7084c0e981e285db0bb44284c9da722201442084f9272618d4a0642e985f60c5c17486b510892efea398ae7af322142174c00505f619e465583170cf200146fd85e10d6a0bb441097c105d22f12176c6b505da0bea174c6790ad21bcc1748ee09393327441d46b585f60c5c2ca800513922b9c678858b1bde35b42c38d931b3e53fc35a8d2c95cf0c5c17d8595000a35b46ee831705f616540028d6d1b7a2efc6f2864515cd379618b988313912efe4e482fb062e16540028d6d0b1637bc2f386a50a9a51cc429884b268e2efa5e1cde517852efe30886131a5a2efcbfd8a5f02ba5f846534df1a31e157c8a14ae7afc22b9c97d4ddf825e13926eec0f7194d32ae07b8caa9393001433c82fb062e16546fd46b585f60c5c2f3947310a61ecc4e48112800b1ad417d83170cf219840028b091ac22c126c9c4f11b2536fe1a0836128ad364e1d494cb28aa51fa35ac2fb00061ad26b7c58b2c0d1ad600286b51add25961b289652ab935be33c82fb0cfe0c5c33083652ec236ea35ac0050d692116a39885105db1f7c330955c800b0bec00282ed0a56044a35ac2fb000a19fc33086b51ade214442587df163e0d94aae92f7266260bc2c38609108a31aca7f8c4e9adf546c4fb46b58cc20c5c17d86b51ac31654a3989158cfe55ec4284803b04e200ca6546b58d6a24542b48b9a922b2e6c174867906e21b541b286f3238d1ad617d867f062e1ad46b082ed0a6a14dc17d867f062e1984ab881eb10be1f7caae82fb0cfe19ec33c8d2b1b3a24546f04d6185f619e418b95711b75357e0018c5e9a5f1654c0945f9869a28c2002c2ed0cf200142fc83171abe4fa22fcc8510fbe0bec17683170cc2191c2fc852b0a6e14d45728cfb1a6a13f46978d508bf30bec17683170cc2191c6a085310a5e2b8c2fc8d3309fa34bc6a24d5f85da0cec1a0834d1abe358462e856915c535862958a309abf0d3417d867f062e270435ac6b503d5356e1a68a2e85db0bec17683170bce19fc3308d5a85db0bec3308d5f2c0613b436a867b0cf2191c3208d6109c2587437991e305da48aa6b0c2fb062e19841b28d5f2c0613c433f97610cf236726afc2fb0cf619e43308f8b1da635aa6aed34728c91256af48495235d356e1b294da9a5f162caae4d25879611aa679c1f72a8932a633f8dcb2a9a500a64dc365250532261b394f89787179c8a54bb589de54d2590c1772b2a08f41364b1d8d1207aa573c15d080e5eb231bd3450db616e431b4a5f84622d8a424d41d27cd133e323864109d50bee17d8db91092133c330890892f71624590484985f619e46df42fb899e25ec17d8d691ba61a2c42442fb899e25ec18b85e70d4e19843238a5f0a5614dc29a8b0f1a3e35546c3849f09fa51cc6e788530d0e4ccc40792e505f64c3a52fc4cf12f60c5ca39884b163e486a4bdc4cf0d4e0c5c2a686791ade37dc6eb85e10bfa14ac52f8cf312f634bc206847f2bd2511c3f393251b421ee440985c310c611544aa928b26ce0eec2c38bc11dda37c252fc5e10752102c959848125c125ee26786791bee)))) (q (q (ReplayFast.packedGroup 6 0x36e62ab8db90b2a16246f94db98aaa155cbd88de69b5b187c7714d9bace23d326c9c5d50aaa171c2ac83fb1b0f11141db4d73820655926b5cef91ad3100424b4d299a520a7a6aac1bb136d34a60898d589a3f10049cc4ced8bc64c822bcd367261a15e266fc113053d32e689e924d0a824982651c5c52e2932361f5941a98a7147c9034c3987fe568a618d5390d3d30a688b86c722092efe2f586630b1a5314a054bbba27a06240bf90752b3643725d0c5c52d992c9e8078453246929e6927923d089e405a4c5c615082611d24c4c06100ca143a4c3d367157126163048c3092ef183c3499870922b198c2f185fd0cfe24544bb83832bf925de3319744922b178c33189152d2d078e15581e32bdd1e5e1a481bb0f2d0d3e1a78bc291ef505463f8ee7190920461fb959d09b200a41e947c58f8a14bc29a8daa8f8b36142958d788eff1a2c1b293d28e8f04446b646eb8ca25e8a31ac66f2a4e621ca8d4427884e4742243c53d2225116e36386fa864b1144ac94321809e5bba153cb070a562cba142c5f50da5064e33887c4832336e414f8a79032237e437c852b0dd6217498e870508b637dc3bf815d02ca54fc651419194f20a7c0dd81910a52149c6948b271b3618543df88f706b6328c19f95cc832329e431a8191194605945d084aa8323064c0c88bbb06e64e146f58325164d064e0c88bbb0c6a1bec0c98ca322c230e41428791263a61743bf428594f20d244bb829e83270a7c31a8a790376059419f877f18a61faa0c8c63514f20a7c0dd8989130a0a146518165067e0c843c49297264a1c1c3a3878f2ebe145494d85490322064c1c8840b07da051406982a7090d0a1614286fb0c6a261c0e383752fba20424c3ca79053e06ec4c3815d164e0dd488b86c72a81261e53c829f0376262c4c3871f0bea4464856913906ea0cbcba686bf26290a165df8ca3050a2c9a5dfca7902ca0cfc1908ba18f124c943bfd4ed1ad118d631a835d194518d61ad836317762c9c19282b11bd50c96c4d8d9b0486185c14f94eb0efe34a430283bf0c6a0c940fa8ba08ddb55645b24635881a20249e186348dd70a7c2958c9a850b0dd437686ea84ff0a142dc827e90b3182c42c4ba78bea0d549a848cf82ba3712408c3092385116e1a694b30d710c96206976d2812116a12cc535094a0964a7d832510ba16e436f477f8ca254740ae86951b3619343258db9094a42743bf8ced10964d1cbe5477f8c9a1944bee823d265a30e453c833119da0d544678df68ddb1a546cd867d056237ac37694110c2a2eec694836303f618d4408877f27a65f7461c4b75894a5f6a587c41330ed298e3b994b491170fd41eb4699854a0a6214fc29f1b5918d634686988acb1a3c93e429f8aca18d46468a6302ca0a7c6ec8bbf264a355424f85170b8216dcb94480b893e518a168c5570d2e0f4430895290cbe161408282d08acb0a7c3458dd88aa7106c05d8474853f35ac6eb85f5053e347c5df93250c6a323453181652ff6355214fcb0f0c2a35ac6eb8dd30e3e15943568635191a1aac6b982c116ea2e9c84e93a5017a08e41bb989b2e0e337c33e869311160a7c6c381f50bca373c41082a5094a154c4054b759ba618d464682c116ea32e4af14565977e4c9431a8c8d0c5e30a42b28cde9ae718042fd8ba73016373a614cd6b1bae1ab45df93250c6a32346aa86750ce230a46e3855514c60594bfd8d1f0c2a104c2ee8469291a07c411c917106ae10ec218826708e208a44774a5f8d561adc429884b3102297a6b5cb0f1ad618d464683411bba1ae46b9884b1b0e4a5c6c94ddd8cda355235ec6bd064535ce2528d728acb15945314d93b1364f8c5d34d738c6a32345ba956e9adf155c2aa85a49ad735ac6e9485990b235bc318927e9adf4bdc31588589ad737642fe85e30c6a32341b5868b25ee21743828a630c6a49746464d2f86d64c1265cc635191a0cfc5314bc38bc61ada5dfc78914c636b431a984119192e160b284a08c6f4c9443187eb26fe0d8431b4b758c6a0d746464245859a091419c4ae7800a0bdc179822329352a3e30a8a8e95631be43684a8f8df61bb24e4c3bf23991a6630292ea8c6b18d46eb83550d3125b609296672a75234e1ba86f88c6b18d458748cf8bd6511231aca63119e376431a8c29069e19bc35c884b163e4de46e948cf8c6a30a415d834f0cde1a9435983751b5a1ae4428815f11171a543498d872982373a422c6f90a3a1b42374c36319711a66531863518521ac46aa81150dd21924328865b307e1a62374c6351852298c6aa8115047a0cdcb33869994c618d461483492f9918d64b6896b000a0b1cbf097dd06a21a6466f85f7102a371c31a871f2a221ba4947481586a25f8416394e72fce507a31acdad1bae1a6466f85f71ba65f840ae8351047a1ac4335947310a6212c31a8805268e145c2db840d1a3e496c6e7858929024c0234cc6991b591f0640994708c6b212c58f8853101e374cbee835b06a20b1c002849b0c6a4be46ec98a925722e9cb9d8dce8d33374cbee835b2fc20574002840b0d32171c2fa85f11bae371c335947310964d1c28b849b094a51ec6c38695126a376234cd7e102ba1f046eb86991aa91f060028351083e5f84bee82c712da25ac38f9511250e1ba60f493150df119ee043802c8cf318f431a862f068251da2a8c1ad011a) (q (ReplayFast.packedGroup 6 0x173c2ea846b2d153bbe7458f3b1cde60747a1957f1e61398675f8e611ddd3a5600189f49c73067c37747578bae15542e3855b03e65284770826c853b3c9c14e95c927a911be07a95f2853b3c9c14e8e270ab21554b6e93e51d4a3a547468215006a155c2ad8e9d07de11bcb9a8e9f1c723a4474980d925161d5cb8d8e592c323a3c980954aa517403c739871d1d4215542ac8e35076e381c20f80812e854a1e1b08ab89c7311bcb488e9288df3a9474e83ef1c7211bc70380d3250e4a2c0a28e930fde3a7a945ce951d1a4a3c74780451d4a085401a803f0aaa156438693af251639cc93896dea5174a3c74780df009235cc72c82ff24fa3a5a943c46f1d2a4a1a938c41f076d473674b928f1d1e0bfc72c446f88de5b1274ace951d253cf602392a89d2b3a949f28e9d044658d4b4a82d305ca38e4b9a8e9f028a3a8474a843b2d893a560198e9507de175c2e38e0704da034c0c78d97239a4a2c7474ee18ab615640248085005a1ca632c865b0336065c086429d9e4e15542ab85590e520a7422592d727aa5b741fd963f1e76113c7984e3790f2000c44d4e1b86d636e211ac13d046936b6225853115ad2b4e22585312775158670a84531c390a763948561053926fe2e785d508e111be21d8ea0853b3c9c6d680ab1e4e173c2ea855724e217542e780ab08de15547938ad307fe155c2d280ab0b9e175c114821f1dae3b1414e8279137d2b4e05585cf0baa4f9c2378f310aaa155c56945618e5202ac79385cf0baa15542ab83bb0ac259346d6846f1e762b4e5118ad3144136b62aa855907f60ecc20f95931bba3c8470d456187761ca405585cf0baa11dc23785611e4e15542ac96dd0aae288c2aa8a2115a63a922b0c5d50776173c055847708de1ca479385611b5a5cd47a583bb0c9a196479f84e1098a286a6d6c5550ab210ecae483b28ac31ca41dd80ab08ee1582681cf3f099639aa2b0c5d50b9e11bc2aa8a210e3e28a433585e70aae288c681833b0d6e214c4028ad30ac1340e38f8a290aaa28842eb85c71dc209ba569c58b144d1ca67938ad30e52340cab08ea09a0739cc7038de1030e3a5471b8e928e532b4c79387291a064f54039954e9b273d646d68f3c9a073c9c0558d9327e64f3ca0f85d51e42173c2378d032811512e03081cc9a073c9c79097352896060c70c8e171a063872a25cf271e425cd47258e511c9a340e2278d02a83f4fccb9a864d0cb21382a04ce15030639229f9cf2127cf173c2ea855724e14f3e7938d931e423a0c0558e81089e4f3a681c4c50a7a340a9e7ce810baa3c9c79085cf08de3a0cb9a8e850c9a19649e784e127e63a229e7c53d1d114e6603b93d48e5302ac79385cf0baa155c6ee872924e311c496b472995a63c9c6ee93990aaa15649e797351c6a3a1c394841f1e4e15542ac83b68e531ca47948f2b27ce49c4a8a47299e6e5a9439487c32a2a3cfa9f3c0cd2ad14f3e2aa85591c6a3d2a9cccddd0aae112c96b93989bbb15542ac83fb1bb92b4e0558f270b9e17542ab93cf2812507c04396e908e24b5c9cc864d283e19ec32c85571e4e173c2ea80ab010e5ba423892d709d64f9c01f8ad3288b3d2c79684cd1cd52b4e2e785d5015611c4326892b1c9e3d2c79b8e6b104a2b4c39d81991bf21c9c3778f1d189a53bca1dc36d1b71507e793941f1b27364c9ea4d019a024eeaa0fc0ab1e4e173c2ea85571e4211c496b941f27334e6479c844f1e5d507e79397350aae4b5c32c864d09c25034a0d85551a0a341c6818d0b1e4e5cd42aa8f210ab25b747aa8f3b0a7a3d0aa0dd633283613142648e64a8373cac2668e68a81b052ca86540981563c9c32685cf0baa19642ab8ea327ca11c474e92d708a23a6cb9a8e9f2d0213849f9c4c51a054f9e2aa8559010e10eca4f96da8cf7012c081867aa7cb3c847504d0b8b16342a9e7cf27277303f49ea807702414e6e0ca81c4a73311442298f28a723564404e52c7a58e05b26ecc3f71bb14e1602494d0a6a310dc292530f82aa5af2986c0fb26154c06169929ea5f31c7c29052eb8802577a972c1512e19403e024900e9e4f1c7c37d8f269dc3077c770488b8aae156444552e183365b3a95cc71f0a3d4ace9d7964489ff13fca9c85028cf7156c2ac80390cf54a3e10d928b851a4c9a943c5d70b8e09aa93fc07f013949f6147943ca47b4ebcb2d52378802143a889c0f3222548ae2608824a39b0114108870ca2f7196c322825505e6560a88bc19f2701444e0a18116a123032406a8e28a0f7162c2c481909b731c7c3798db8a0db188c97f8bc29cc30bfc7304db98aaa155c2cf8db8a02f155c2ad821b04093a6674c804d0b9e175c1b8939b1d33196c74c4d559aaa2c4a807c03b0ab6156404680fd00593bb619483589bdf397473785731cc9378e7768e9a9b733d646dc85550aae06446f18dee9f173e2c1f883ef1e693e2eab18f429e4315542ac96309ddb3a3c2b98ea49dc3179c335923728e53b562ab855b2c313ad6790855f1d6138ee75a84b91c753b0e0ad830f00f2143a74ccdf92f1135c663497171ae138de173963a9bf305bc0b8930a9b9f373c76d4df7833e4ac26f0cde1031205fc71b4deb845235ba6f3c2e504d9379634097029bc34f9471c4ddd88660eca6ecc5570ab213641eb4dd79d52157c7614dd39d323a326e7ce3f09723b526e3d66f1e99) (ReplayFast.packedGroup 6 0x39946f781d107322e3455c81690ebd079e2ab85592df50036005812d0abe0214062800101860a749b2804900724c2c947864d0aaa155c77781311e3e222c6dc81e7001a394471e84891c91003604293650c9a03140618f1f1b72002c2af804900724c2c077928f0aaa155c00682d704b63c4c7608f0b09134e8c2b98db283cf096c722400d80a601542aa81170e561cc43a087592d0e079c73b8ecd001a4e8c0b6412d853a02141d9804900724c2c077928f090a095c0298e6f1d9e3a2c75d8eef1ca605f424481170e621d64aa540018766012401c8085261603bc14e928f090a095c028805300aa002c01b8463025a3cc47378ecf1d163aec1cc8eef03a2394c0be8489022e1cac39886fd0eb20002244ce5304ae3aec16b825b1e2904b614e8257010a0ecc2258463018a04b4947800b0c9a173c2eb865b0aae39dc73a8e571d020f0c0e887c30ae61eac37783391cfe2ae43b28db906da2e32096c29d04ae1214042804900724c2c07783b30896118c244865b0c9a4a3c062800b074e173c2eb85570ece1f0c377833909ce36e405f812d1bae157c75a8eaf192715cc943412d88c6012401c80852616193432c8555160614d457a84e1025a0acc68f47c3834e0a3c05f47679e1239aa273c29d04ae1214042804900724c2c07783b30896118c244865b0c9a4a3c0da80530b9e175c37781ad067236e477784e71c923b14758817d0ece1d64398811705ae096c7854767ae32002a273c0490072021498580ef053a4a3c2aa825700a2014c02b800b074e0e642738e3d1bae05f43b3872b0f4655d41e04767a51e095c75480490072021498580ef022e0b5c12d8ec089cf002c1cc85570ae60f0c55c87a502d20dac7574169801600dc2aa855703a2157c37f81691b65122632d829d251e014400580370bae15542ab8ecd1d723a247368f2f1eaa07441cc855f0ae60f0c58a8db30f4a069c37f833902d2324a242c4031bd50ece042804900724c2c0778f0907650b96172812a876f0e641e043b3853a4a3c0628ecb05ce030c14782ff1e390b9e094805300ae002c2258463288a3cb4095839905cb1cec3d383c0853b035406b909127e63b640428f091db9085610b821505ca3b42143c3e126b101661f2935880173c9cb9a8f2700160ffc6f58f2705ce002c1ff85550ab20ecc21d85d70b8e591c6b7400b8ece002c02c8f4304223b54764405980161d9c242800b050e08441db87671e4e0b9c790829d09123b1c2a1805889133b543b342e58bae171c7558de72c69016602c80551c7a382c731963505a606242734287876e002c02c80550ece3c9c1738f21053a597472982872c6a0b4c1728f150316122470f84e79b2e5baa244c7670016121614382571daa3af21dbc00b0ece5a54143ced51cc5054e0bf93b280171d9c79382e71e423e2c14e85550ab20a1c79a800b1c6a054c70c959b1d0a5bb47928e6880170a1c6ee8f2b0ece39ec14e8f2705ce3c8479a80d71e863e2c2aa85591b1e393401995b90e1a1c7439683b7083e10ec0058e18850f371c79385550ab249c479382e71e420a7472082e71e4e3c847c587671c1e37742428e7b053a051c7568ebf09ce3a0c386805d275e1f0c74382871c925f9c74042879e423bc4b4a815327aa38c4acd807300f212242278e751c4a187c73c928f056e39dc13982869de3392c2268e509d0739ec14e814709ce01743e18e829d7f55847934ead85ce3c9c7908f8b0ece377473d829d028e15542ac80330e1a01749d7872d0f86002c71a8e839e4e3c8470b8e152d623872005c767053a3c9c0c4809f0016045c169966d27a9121673d829d028e3c9c790803f0aaa15649ea83b700ca01dc21d8e4709ce1c3402e93af0f8612147948e171d0e38c47418189013e5bdc0038e2d099635cc7334e8782fe5aea273c033006a00c42738e009cf73b549f34e41818a3c3c72380852db537766ee8f269c1f3c9c2aa961d053a3c9c1738f211e76035cb2e81471f163cc40238e0f1c3e00c472096e69c1f3c9cab082e68ecf3c9c1738e7b0ece15542ac83b70876383a73dc5d70b8e155c2ad8f01042e08541088ed11d5a3afc12a967c8ecf0a749e78f2705ce3c847c587671c820a740678f270aaa15641db961d083e3cf47984e41853a3c9c0c4817f1ca64ee47454767853a3c9c3b3818902fe39049dc8e7a8ecf3c9c6e3829d019e00c49e78ddd0ece3bc2718ce4b2b363a0a6eec5552c39371e14e8f2705ce3c847a04d8784564d6a173cf2705ce0fec9ea42e79e4e15542ac85c705ce17546c344e79c125a5470742e7853a3c9c6ee82e701ae3cda173d4091e9a58fc79382e70aaa5874a048ddd053a139c743817d1c9d139e32c864d0cf6139c9f2964b1e6e393c0c58f1104b6371c6c242e7a732566c77d83091df60a741738e311d0e06047884e31a81259dc77d96951e4e3774a04829d2c9658fc7184eef80964c32718cf271bba3e2c14e803f0ab615647a18eef028e012c07d93bb005a02147184eef853a3c9c2ab8e6f1dde4ecc26092dca7334e6479354099e4e0ffc6b7822b1df54fce06a80cf1c194f9e02380451d894f966818f2ca79f051c77b53bb80820a7479385572602070413987490e9e1c84ab4844b25ae4eec9ac80351d665a9475853bb84164c9c7315301a76e59fa787c0d71e1d4aa60898bfea517))) (q (ReplayFast.packedGroup 6 0x483c02b805500a20004006865b0c8a5964445807d1e7e3cb4681805304ae12141788f4d2cd602e4aa440538002015c03e805500a2003402985c70bae09a401c865b0c8a4b94179875680fb0144b2c888b00ae002c000800d04b63b7479f8f2d0196340c71796c5083e01f425c92e51c9d01f60058d351a660eac2948f4a80af1c7c02893510019015600080c516c9014e76e80cb1c5d014600692b900160e9c2ea85c7087e5b1479b80cd1c5d004e198817a8003003400086590cb6026c02b8001013639cc07a807d000239cc0068039018a014c71380cb01063a4412b84851d1a405c009804f11160fd4b2c87e91d25004e00580011d360e64752805100aa00dc7478de303a2004c37f87ad0ebe0f0c05681fc81370004006811701363a7208bc001018a033406c8e271d2249f48e6409bae163a8203ec001001a00847848ea080af3a7406680d91c4e3a44029825704b6043402b865b0c8a0bc408e968c80af58ec74940538072156c2ac9384801b015c068800d00a6596444581171dae397c0688edb0996002c1cc80c71c52000474880c50c9a173c04d900f02a239e40e280f5033e04b403e8ede813703440638e2900023a44062800b074e38fc6e78a2d0306026c73c83ab032e112ca0b411780a60034b2c888b00ae031c00080c500160e9c2aa8557090a045c80b8ba51cb2389c74f8ea51d1e378c74d82ff09963a5c6c6828f1ba650f4b4a8de11489045e029800d00ae031c0008e93022e405c71591171cc1045e24281512cb245ec4458ef701723c04a0d95488173002c2aa8e3b097254e472996730abe3642029c05701a2031c0698001018a3a747168ed91de64a3c7638e671bee014a006c057001a034c0008e9d01a2582476c400d818a483c02b80d1018e00047138e91001a0004242928f1bc63a9474d80491cb21004062800b074e193432c85550aae3a8c27584cd1b1a251c6e987e9044245ec0aa8d1e80af02e402b8e151c060004703864d0cb2155c2ac813509ca045c1fb83d5029237fc06596091c19052602780011c0e19342e785d70cb6156c2ac819f032e1ca405d80bd1c260ce4377802d27ba36e209ac64d0b9e175432d86530aae1564322888b07b6406c238934b00f2067c9938e1305fe382a08bc0011c0e054406281cc8173015c70a80011c0e03143268659017262bc27240b98c9a196c32985570c8a4d0c80d40579c06193432c83bb00ae38040788e1d09d602e4266800b073204b4579852915e102e6266800b07320eec0008e070c9a173c09685611bfe067c03ec6ef15a636e202bce03022e002c1cc8e0300ae385c0668dff201e381407a8e1d089a04b202bc0571bfe032c7068e1d090a387c6ff83bb0c9a173c2ea86590aaa155c22984eb08ea34146858d0680af0004703815100160e641dd8e03018a19342e78659201e381407a812d1c3a13ac56981c51c7236e2000c0570016033c064829d0002391c6ff8485251e387c705800d1c2a0e642b9807d1c0602e470280f5026a0f141f4965e826b003470a8117899a387205cc00b001a38541cc900f1c02387426696e3104901f60678001053a391c2428e1f019237fc9478e0b001a38542b980b9009235cc03e40b9801615542ab803d022e25c203ec001019e0a740648dff251e382c72384851c3e003470a85730092002c32686590bae196c2aa85571c0a01f401d81490172384419b8ab9062a384c0d3813509c2347c1108b15022f157c70440b980fa00ec7778001019e0a740648dff251e382c72384851c3e003470a8573001615542ab82551c12157c05c81a7162902e632685cf0bae196c2aa85571c260ce455c8b1501721bbca1d8bac80fb033c0008e05053a03246ff928f1c16391c2428e1f001a38542b980c50c9a173c2eb865b0aae045c12a807d0f86384c19c8ab90dde386a03ec001019e0a740648dff251e382c70481d10016391c2428e1f1c0203cc0be800d1c2a15cc1cc805100ae00dc03e80130e021eb43a283c3078a05b42998e1c822f3814700817d251e382c2428e1f0bae196c3228e11066e045c01081691c26069ca1b917b05e23c8c4ce41698aae0c5455c899f0ae602ec0f38e14822f4a3c70584851c3e01242ab87c31c260c5443b8ab9133e4c2c2b9813111163852029c2ff1e35000606b800100160a7412b8eb300a6157c79d8557106a3bca029c0d7053a095c0008eb31e1e4a3c76380490072021498580ef04b63c3402981691e3607943ac873105fe399c33d8eef1c8a392c16b811683cb074402a81e482d30a740b4822701ae095c0008eb31e1e4a3c76381d1009200e4042930b01de014c02a80c50cb2196c14787c3287a4a2c733810d259e079479c83f70ea63cd439a82e5899204aa0b4c00101ae3bca000c0c900020a74715822704ae196c322825b1cf904b6029805705c90006000800d88c6079a000c29d00025c2c024867b0072021498580ef090a00341738e6a801b193432c867b09d60a74024815d00720214985928f018a4d94061816f1e3e36e40068ecb1e9a15cc796400d853a095c00583a70aae2ae475b85550aae36346d9836b0d160b0412c4001809200e4042930b053a4a3c242825700a20314326865b0aae0ecc0009365018609cc1478831025a079c0b4800d1e3e3aa47588eaf192636e20b4c0ef0016155c72b8e5b1cba) (q (ReplayFast.packedGroup 6 0x5f0216ac56b0cc20b5416b86450c690b5e00a806700d60adc2b5803d26250b56330801500ce01ac15b856b05ae0b5401e95710cf64c4c18a467b85ae1984ab8856b025a4c0c32288fa8cc30b5c99b856b002a019c03582b7007a1984989891c8cc30b5c2b5885d0f065a6432289008ca717841b3860b26c24bf499846358cfe0b5c48d88ff0b5a0d0c448456b85aa263416b82ab0ad517c60c190b68ad70b544c882d5131a0b5c2b5897906de48e22b5c2d5131a0b5c01e803f0be215bc2b586610b0e5d1a2d6c2bd184500ee0358069062200ec01f91c912250c360b288d685af005446f801500ce01ac15b801505aa239446b86350bfa01a40338039007a01ac03685f5262621b413588cb045a5ca216ac653061a0b5c16a80150b5a232c1b5893485af1984336866b05ae24e2329c30d002a019c01c803d00d617dc11e82b704d50c3618685ad86ce16b449a82d48b5b198c336893c861b0b5400a88cd061a23421b6c36d0b59190e240924c8c6b005433f88e28b5b08c442c42d585aa24ea273c6630cde240225ac1fb0efd0b5616a84b511ea0d2c15d8635110512d61b2868b0cda0054034806700d601b42d682bb11924d3c43842d58d1619b400a82d50ac2232c9a7887685ab19b416a44b390324bbc9c343b3a06e419c2a1906e8753218440995f685af00f401f85ef0add0b56345834129b10a3e29586370fb9095e15292f2822f01a401d803f00d612d4259830f208d005616b8015022e1acc36a8069007e01ac37983b304ae17dc2f8892512e60ea418791ca84af0ecc00a86d5022e1acc379823905ae0a3c331867f0d4e00e401e826b2d360a9419d825712e64fa442b870909cd095e034803b007a00fc035856b291a161c18888ff209e1a7478191cb228e0b5412b43b38472005408b828f0cc619fc2fe85e307665a6c19d836528ad0ece00a8117051e198c2fb85f11ac20b5c00a811712460c363b194ca85af0a3c08b8015007a00fc49d89150b0e1654c2c8938851f045c49e866d007200f411c81910bc60a3ca6586b7124e0cecb07428f83221d8c00a4117802a00e401e811707661ab4186893d124e08e4b07871f051e256c19d8357213a225c48e849f120224c40b28361057a14dc16b430d87660a3c1d9812d022e194c321830d00d601a4188803b00da2464489891b0b5221dc2ca81152099190e0968015007200f447d88eb047217dc135828f11fe0a9432188e68ca70ecc322c3572ed5190e1b092388767005401c8239022e24a42fb803d04d626342fe82a52c1e0cecad343a7963e1382186c0030029045e18683b3025a045c4ba828f074d045e00a8039007a190c11c8191022e17d413585fd06760a94ad34643876603dc962828f12350ece09680150d1624f449c866506ca5d8449d430d927e264420f806900d60ecc2b0830d00d201b4287852505b9158616383f28ab349e4944898489cf0d941c644e18a622612223c58d12e1064e0c98446896f4e0ca0a448983764e0cbb64485894a579a1edc5e30d750b9e1a0966085af58b4289420da06a61e485541e7a23a60e481a41938826125a00ac2d7002a079a00bcf6d205e05fc812401585ae064c00b801502f5064e16b8193041a576c458420d841a576c45f420dabb603dc455419385ae0834173891d12d60f6c4b586170df6064c4a5989b117d064e096897505821aac24e869109de064c493841329110f6e498806900ce01b42878497032211fc1ae83db06ee22fa1edc03b007e483490884b920b50eae9119245097241a2173c2d7041a0b9c07b891a85cf0b5c106811305ae0834035806d05ce2144c2a83ab0b5215741d343ab85ae0834173885130aa01a4036850f09f20e9c2ca83ab24a90ece07b891e87571bec363811685cf08343ef82e70b2a4e741d3c0f7062b2464096891e85cf1a149c9420d841a0ddc458420d922609cc49e8069007600e401e806b0d0a0b041ae830f1f46451482290bb05ce24fc1a0958f0cc653cc0a28779107656641808733041a1d6a173c93d00d601b4096893b127216a42ca91c485af05a414ec37328224d241aa86fa851f0d5408b4257907212dc38a41699286264c0b4811083cf250c4c980f71241079603f80c7272202ba0b4c99307e65c5c1638920829354e464c41358bc64cca096c6772501045e11c85f52d3502e602680490bb6174415140ad82de0b3cbc4409ba5b253c4100407daa860014b5940578d5a1ac41ac405599be28c2028c9ff00a22814500866100aa2ae42c68ed300a2281402b89f880ab014450289f900aa015e29589f680ab015c4fa805513e253fc2c38051140a28043308ed280af27e402b84f51401015e0288a050d1227e4297805513e219844ff8ee710be1f7c5008ca90d3627ec2c68ab90c2227e40288a050d1214bc3208677140627cc236885110be519c8a54055940201544fc8051140a14c4330867f2b4a261202aca012a7227ca028c9ff00a22802029d4ff1571014600289d500a227c44f9805313f619dc1ac8a030df60d2c6294053aa7227e433086450c8617842ca8c9d0d4627bc420909d10265f044dd405193e627e4330953900a227ec33b82ae80a317842ca97f11ef9003603f93912d910006000800d00160e9c2ea85c700a2399c0668e232d8a4ae421f4051801a014421b92f880a339ac000c001018a) (ReplayFast.packedGroup 6 0x25ce0fa932e92e30b3c0b7833292df181cb24496b8cce30c24add53931651c5e2a6907b0d1e1c5a4a5c7c92a25251e3a99725109645d24a1c077292d1ffe2f284810ffd24fe2f595e5282902de05b82b529ad24f62938dc09277180c2fe94ce927308e4ba84433844e088c13343b188660ec249ac0892de505060a08503278a0aa2498c36524ce326a494c67f0a561b5a2acc5310ab1249e2a4817f30c916d62db85b5289917462e585d1085e0224b6c4925923e14aca2e47cd923e14ac3e649238d761ae42d5862b26a92486295891f0db64d14992950a921b0554b6a42e581ea0b9236fc68b123e4c9429586a7093e14442db85bb0dbe243442e491f8a56218c941491d87ea118cb82491b8b8a1b9a48cc35f0682297a485c35f0682242a489d28d2d95047608e82f290570e449e6882a8807100c24c490b8bc60aac9ed86ba920b1aa4afd43a5882a0e92480c5e32a7a3b9a47fc5b10a2123ee1a0836125ee21743c187050d7218c48bb481788f6205a47ac35f2bc523ce31e83228c0b1a341df86050a661034252935308a9005600a8d1e91df005474c48eb802a37e2473c0151dc10c8600a8320879f00541e748e5802a275a471c0151b4d237e00a8a6a91b70054a3a48d9802a4eaa46bc0152e01187600a861c8fd300543f448d1802a4992466c0152a5d232e00a928491930054aaa48bf802a4ff245dc015262922c600a93fa9047005441148ab802a4cd2450c0152635225e00a930a91230054961402d802a00b203dc01500f5206e305881a91173e748cb84212319220eaf687678ece20e21cec6af073921deb2b86cc8f2f0d9c3cb48718a4e274a40bc5eb102d0a1e0238286807b0fb401e480b8d52202a0e5c1570395096634482588dd7197437542e98bc20ba2436c1131abd206e344881a86071a1418148498cda2122435c6b12905219e0a5939a90b31b546d6434f8cde0d3a246c41309190ede1ef83b6907b05f4889403987ee00e2057c0c7015d20d6002949485e3001417842f7800a0bda179c00505e520c633498aa8d030d74bc3459d8d02167240cc6a9229920069ea880085b30af416c47ddaa7220f23e1c6752a4d1eae332907e8eff1aa45b147678cd257aa3afc66929f91d6e33293a08eb31994bb247578cca5d3a3a9c3652ee51d1602691268e670014b0243c784220f1a394d6a90a824eda143c0d7050d003e09e80f1099a003cb3c403d8a7a00f238cc5b306391c562f9925a8e2719d4a9b46ff8dee44fa37ec061009e012c03286410c8e4ad236ccf932252108488e469d8996404234dd097089e426233dc04f009244ac7f0844f2245198614488ee85eb001417a41cbaab2072a322d3b509fd18d631a9539053e13bc57d463595ca2b8427a8aea8bcf038424b45a5889636b456b85291615161600a8c7c8aff0adc139871880fb055403e456b81924c02007c7270f4e02c400783c08acb01cc03885a68aa702f430c8371288107fe00a86190d2e0f442c28ce90aa607fc99a93fd026213aa2b0c6630cda35222afc0cf1d0d0f9e1f383ef243d145e01980311ed1139e2f0868309ea271a261c68309ea500a255c7df0ef61a14af683010b0e50b213cc27b04f245921f9cff51fd609dc80043b98902505429393470fe24a7218ad05903123ed2014c025005205ea186c6d922050b5601a95228553050409541698f124dfc99288570a2e045e2d886ba80db17d4133826d03ae07ca01fc4ab0f165f2a01ec145099213fc9e2882480731364ace802907ad00be336941d2f5900662e285d304dd005600a802f003200f446c40198072005401788cb058201b400c83410bce19aca29830d10d500f601e803f291901b601c8015005e0d74465402f86c601b401c803f007a523448c80192ed60cec9f488570e1221443ef877b109621dc48e866b0a9a219c352802f07e60ae4342830306025574c458715071a0ee40a0820f07e2130c08b82a90e2501b600c803d06820d7c036866307e60ae4b97816680db00fc01e948d12ea5d6400c406b96a6207a01cc5610079006601e8039007e523400c898c80cf3f8c13c90e6803300e400a88e5055600e44bc801500ce01ac03685a9056e00e403580150032080447282d5132e60044c1858903f64552034ceeb2b5900f601e82d502d100f600a8069007a238a034c4e7055601a201ec03d0cd201a42738039002a006403582ab11ca56b442887df309a236c10096ff300101a645d819100d601a4188855f0aca0dd418a891a8acb01ac00a80190402237c8ac82b103f625fa2afc01506c6237a273c06b00d20c4400a8067056e00e437d9184807b00e400a803d007e241446488ff0bc61804155890109ce1a14bbc95fd11f6161cc2c4447894a145a01dc4f523b500e601d801500ce00e401e806b056e099a01dc35700750b761ae8564825b17d4365403b8abe04b400a801900d601b4100856b06aa01ac034831100760b7448d8191062b03dc49d42dd80da04b403585a5062a0b748f24315802a238c48e930312010b7618a844680770054035835500d20c4403686c70a1e00ec16e88d111e64c0c49d456b8c1e1a4c2d4857e8abf0b542af86451215157e16a88a106920b4c4b781bb00d2019c0e6855f00d60c44b99455f85aa25bc034806700d6544418888a1039a4aaa18ac5950b1625fa16bc5e10abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c0c68f7084f309e41f94e25934212044d546a195a65ee430f86a09c47086c0ed4e1f82160ca46704e1d849a097c2ee45d78b8e175c1364e1b86ea05d270cc9af0b1a26ca70bd05302fa430270ac5cb29592ab62e28aac9c27384c7d8818d03163dca709d0352ae63e4a708c375036133962ca858d19c9378e38f86fa963344ec86d817d20e52b566f18b1895a72b4c56a847f140d1a8635090391f2e060c8574e0facd258f2706c3f707b1098e12782629c170554a1046a3870e46f2350cf8520e501ae03586248c571a8431586a29c131784332935d2805381e155882a9c0b378487c4e0387d60f9490e4e01828638026fcd8990c4937868de83852361311e0a1904897bf44ac7ef845322412c56023804500823fa220cc4192251156ea0c8405044900c6019803700623dba0ecd61f03b2156a069c0d316290f7e91983df24452c666fc902c8423082c103821081a703540694b1581a603640688f8e93732c54925488b8882222c6f08bdf1372311a58ac54124bd225e44b8b190b1a2c524bdc2ff22b5225e2ca897a821b043444b408581b602146d880c0883343c430f913a844b169c2cf822531290f9e30a8471060e10641eb428781ae07043a6874f0e220a1c1f34dd781aa375a6e7cdcf1bad378e0a18de2864f0c9c32f4dcf81b2373a04ec07f00621c4438e809c8ab7156c32f4e01a07a187c8264dffa1d6187c880499784860dcc1514139932e04e241bc837053d37e60a1813d20f937de026807a80b33ea402c8fa49bdf37bc92883e5246937be1f783e1247d034e06980cf01ae3e6a069cf8901a643ba6f5c8ab253118a63148fdd018e3e226f3cde71bd6034c0668f5c9bd73e3c0638fde9bcf033c06b80c91ec1378e09f901c9bc3468c2a091969bbb012406d807a9baf55acab38ff2906f163441b4629819e03247af46278c5216ac3134dd38bc6198c8364193832612621c4d1bb0712440a46dc6af0c1e024c46d4dcf81963f7a6e3c5a712ee01ea6d9c0cb01a23d726d8cf1f0185016602380589b5b039c24c4da78a5e149c52d4af1883e5b7a570caf115c1365e02180330e06363e39a922b0a0d363641295312b41362e26c814f0a1935ce06e81cc9adf1abc35686f49ac31abc35686f51ea61ab428f4c85990a5c5c6e04d5f889e5a947f283b69a033e440c390a898a70014171865e8423084410b820f22b908468a782112305091e123802c986319dc2f697a7283129ae16786ea920b127c4924781802e06343c0482d830a061c7b440179f02005a402c17f02fa3dda3f0cc3121bd003e1f0844d001d1d6e9268fc7084248a238bcff7089e464a338ca7908a2113480545f18be23e7a27ec4fd146d18fe29484f50fc25db231cc0f7143113f662984bc85c353d417043198a5628fa170c75b150207c425e81df0322226c35582c90596194415c8a6d0bc20b8450988a11472295c24f86710e2e29d4307863911e10b8625e819105c20c642f0854d053e20b43f38a5709021aac205941513662924c4d89cf0c025e14af743198bea0a7c44d86570cb612f416482cb058e08c418c89cf0c2e522445088ab1426123c56a8a2714ae338429490d085c312f414f889b05c20b2416584fd0462273c30b9489114222ac509848f15aa289c52b852923f113f60c885e10a9a12f40ef829f0d56197415c93710f0e1e249bf8805264a28e452b849f14d619c4af4863f20f626cc513869114ea13f4524482d902606442f0854d0bea0a7c44d82c90596196c32b84812bde273c11c861714ae177448288ab0bfe289a3adc4bd01ee1a140ef8a370eb607c451944bd858e280468082d3057227e434289f313ee5954a9c8667093e1aa441d8839105a4c743e387770b7612f418188090469347e3bd83029a17198caae4d078fbe1d5a682c27306f134061ae987d058e0d74680865106ca3c7c50243f98b3e0fe496b96128c0b11fc3024d0387f61262680c35d058e267a16fc2df257d32a625294272ed93276477886a8c6702f430c83770481108e2f288130f66108c31986209933228497d458582ae03ac2c246398c265222237d4c3266d0c2e35484810816189440f931d0c720c2a00ac0490029050607a83ed08de54e40a04467849609742334c9381e2597a63ec1bb26ed248e1a68d5d1096248a629c0f7032120ae1af833d105509660b2825883b7076c1024c31a1aa15048584c2d82ca2aea589ca410a6a293a4e3cc770a4e3212487c9c7121e2c4a611c7f10a8d2d8e15d868b19b9249e3d9931d0e0e249a5a9d2950b352c06085865f28c205ea57fc18f031a40da579c5cb0b8a0124027847495e32bc4295852f18152bc660b853518192b866168c210a4e3052487c90f160104e609c924e95ab120423c8a2495a72984507847b143d29ae338856294bf0dbc4dd49ef9f66415c0c4910c93af42dc86a861f21c1274e1b58d22938f271c585852715fd271e297852b15e1265e2a0853f248d17362e685c52f3d264e3458300931b362c4c6485990b214ac56a4991ad6a5adc0bd498d9a0213c46d84297852e4fdc2ee48f38f064c740b2972d0a26170447949838692569a4bfc5b10c5e14421a1c3430b59249e20585e50902249c28a497983ea5e02387c00506a61c3a18ec2bd067a0c72426c549109a1aea244c53308fe12224bac317000a01d411196b305e5) (ReplayFast.packedGroup 6 0xb6e20095d108ca01246d684290d5a39ba047c2f905b6023c0aa84eb0ada5c8c28d456d8df613ae16d84eb011e05542b644eb811e0554b9182db0eda366c356807c85f30b6c047815522f2110216dd2eb011d09ae13582f905b502d618384d90355023e08f808f016a13ac0ac856dae46395a275c20d1972015205ac11f016a0254200940f035902d6047811f1ad61304275819f016a069cb4f841f213e437489e90751f8e324c9d4855e89d7047c6b5809503af2fc40d54193860e13640d9410d827a365a047d5bf011d02ee0758496812349248d1861f24bd023e08f808f035a04bcb9184db0db2380410689bf0d423394aeb86ee811f1bec36c81a70092047c35686c5011e02f405d80b5021a1be434a86e5267202441cd8e8b316a064c20297932b46522cb098219265d064e1cd8ad5041a53fc2b685670832222c7078e4f1372599486d40918d5a0124200846308be064c28784eb00ea12b445f97512b3e075c3cf92f4811f1ab40d38049041a26fc37c86950dca3be46d880230042023c04897970bba2b4c79b46a18d421a8a36cc11f041a18a474586fb0d5a1b140d58b13025e136c26a84d9026222c432f86f91e3e3be45f8850f2e4635a403c83fd289e076c01885670db2084458a8e0f050f311c4dc82869d1b5e4c72b4e479ade405493084512499047e08f91e097e304bc26c8bf10a1d064e20084990be6064a436c29f10da34a2489cf9d210e40fc4898ff49adf3f1c83a9015213e244e4898824861b0c348c249bf81c235a208fc11f011a069437c86952d3a3c7c77c80c2823f56fc08f424f860e26fc9ec411f849e0554c5a811e849f093c3b6c6950df1093e7238e8b049e35bc74689bf02161db437c4e8d9c8e35bc0d183290df21bec37286c50052387c2ab865909d60fdc1ea4e47849e4f1c74683071c8d3a3626d81b09c8f391c745c6c10df5391e12781b1009604bc08184d50656143cb91817b07fa021c22085c71c8d38063df86f896db1ac4a6f424f8802093c6b548019c023e9a195c6b10655093e2878ef90df21bec03a89430d2a1b04362898b079656341278e8b0325093e30a86af1002093cb8e432b865623ac32f40a3814614c42958b6c81472e7c2948b76814302844124059904a00cc39b873b275e0ab4051805881431cdc9d780a099cb339450fca1f1d1a28ac2958a1c9d1b14a42988a5a943f299c50f8537149d0dee70f861306f539ce9168e73231d0e6ebf995d70b920e6a717d05f20c641dc80f84cd076d1d4671787509d171c7c744c6ad0216021c1aa817a9c030aac0f28ffa889b467422691928ff7493cae791a883bb176c0ee88aa888b510c1fe8445274d158e3fd8562988f38046234e379c6e2292672d18123860e1c87f491bad0a0c3a36cc4410db244ec672891a92d303044b496c50826517a727cfbb0c3e3f126ffcdff21f1369e15a82b300f52c4e02581ab10d10c6618c8a671b4e293218ccb131b4e0c62726c00313ed38ee7268e3b206a06048144e3b9c9a062c71d4e4da0aa442c0be90c49c834364838817d22710bc617782e105e5082610c820905920bc22e3c5c71c82187c20c906503123eea58ccb191c9d1896913862499d73f347b181831fb1339e89e8fc702fe437248dcceb19cd1b3e36786d10c82246a725c40526dd2a2621b848e8ce319c454482ab164f392c87946718ce2393253cc671164e29e2743c615082639aa06cc0cd01b23fda720ce4122752b2614b885a8adb4e9c2b6826315910c5618a91109d0b3a140ad82f29d0b0bcca1c82f69cef39dc7244e65a7be20164028e6520553a0e7bd8189203d36ce2f185e5142918a66d98628805f102c0174e81831a062c7bb4e7f87d60f949104e7ba1ba41d40c18fc687bf123c0e383de9cf3187417b4e779cba062472d4e3583123e7a701c2cd00590f7e89e8fc7249a38d483a4287850e5b9c70183de889f434c7ed844f219939d64d989a501ee267a739c61f2449111622085f32886111420a83b49cdf02940868e6a9cdb05f40c590c69cd717dc12985dc8ae715cc8d5482d8a3e395a1f9ce4913ae0fcc0be882c9b6703546d94e69830606147da4e678bee09b2732c1891f0d375e85090890c3e426a2b9d1570ae6464a6e7cdd71b9d398e17f91c68a37146c72b438987124612730d5030a41397e89e92070302437272ecf9f1f96187c7de4e5ba08241e430f906a9cb338949264e57a49a469430f92629ca737c48d54e518c2e5222416d0410c3e41e2106c82d0419393e867906502fa44a2726d12f20d605f486a4e3fa0ea44f40be90dc87e7275c724817d20d509e613c83f31c7e4622725d04102fa42da724d2bb21e51db630a81a506ea11c420d817a873711043b6841307fa20041cd846a9c8f2b4c351443fae6a10fa6d8cdb1035500962208025082e521a258c02b09611a8e87c86a322f939162fd85ff1445390683981891f89171e8788f9d031240fa21fc5c70baa10fa58cd7b90c3e2c62123d61512e2091a71fc27d22a538f6ad496e49c371abc0858e1b0f75043632d8659021938ee0c290aa9c7318741794e3583122b4a701c2871c065b9a2b6c3fd0ad938c616482f49c5f0f841f791909c5b0e1c8e04e2b84ba4f82416cf85205205fc7b94781a5921eea1d1d031031e3e3a00bc781002e20b41d190209c530cfc1a68abe9c4f)) (q (ReplayFast.packedGroup 6 0x2dacb148413006e002c37b403780021004b1480ed04364cbc23b82a509da01ac9fc835b067600da035c001080258a404a842d16d6104c035851f035611947a98e2a80d700042008b6b2c523bb4b5c8255246e056ca8f82f50cae427201bc0070062171c5988b53162100c62f1806a80171abc9fc86e51c55001e2fe85fb16490006047845b011e001c1968d930802577caee800b006e130404a803100023d647388e551d4e08541f58043027e56d2018c007065a364c04780950802577400580372e6a173c2ea84c11bb23c94871841f1dc63d647538e551e66035410a8e7f028600c21bdc5550aae383c66c432d800e10142d1429b81462dba09dc48105b5011e802827704f63fba003c047000e0564b9140d38be24102023c08f08b6011c04780d30a3e524c9b5817681a7023c28e8007080a5c8c03a85a728d61a5c0a780612f263be404780470bde147c35686c90216034c2f7855102f60f3c196925b05364f5a069c69706520dea04ec5c90bb2110a023c08f08b6023c28e8007080a5c8c03a85a7011e027406995df027657740ad842f0b7a1ab4735857b0c261844338804681a7001c04780d301390be65158a27000627c2069c4052e46147403a814f085e169c28f86ad1cd6184c3088a9e813b034c00384052e460be40ad95df083e027217cc007029e5c8a11ac0830db1075e070969e832706247d540d19c6a410204ec4c1032643cc7cc80d10139064e8478fab111642fa09dc9690a3d027681d8f992162216484140598a5249a2023c9ab134611fc8ea4007813a023c02384012bbe57742608ef91ad609c428784990896053c21a8431032601640eb862903620ca417c851f0d5a1b2400384d708c21eea02cc047013a35ac04784011df212642188435083e143c0a7815b027653fc22582712bbe5774260846508c6133cc298059046a147c356845f065a338407782f91d061134b2f873b0f4e38bc1db81891f6d0be628b9082846b201428b8f7880b3383c02c4193808e100404795dd04e2577c04e8ef91ad6064c24c8431083e53fc225851f2832225c3a891408327100424c8465086a147c356909d10b501668d590a1228241e406a8058808f011c069c51d011d011e02395c1046a053c28783dd011e011c04e8f251cb600cc8bc87fb09be136c20f84c11c92050c28f86c91d120fcc02a85411ce64674928923501aa085c0184047813a08d47928e5b029e45e43fd84df083e130472e844925d20be40698195033a066c4eb8193008d0be611a84df013a3c943fd841f1df262bc26080d381a6392216ac9a913660ab64e589a2846b02746eb8235055a570472442ad811e10ec02184c1027e16f417c8e5b0066209439d87351ce60b5406a82ad078916f628f808e878b22ec3814235813a1fec77c920f1cba375c2608e4911625ae472d8e7700aa08d42a082d3154a475204ec45b011d01762de8b2c808f060c50f4031808e1c3402e879d0f5a0f12003c031000e3e7c8c9918f0f7a3fda018cfcb247e48b43de9018800f00c473f8217013a001c0a18f7720be3f443dec3b700fe3f9405840079fae1c4400387030e4a1e8c05883b7200d02767eb90631f721134805814301391d467e5907926ea40621e2c399280a0f12226d06303123ee2069cdef1cb6050c72e80d31cee1ef4472919d089a15043a847bda4a248fc2a087bc91cb085c30f8f3d2469145e28b80431f3240ec8a090f3223e04f4412821701a2323216ad19d2356035c1f782d504c2450a45dd6f107d64942458ce490982275c6eb888b827e222607a812b247a1cda42cc82527525b7a416c0f52cbd200620995d48f3f4f1c183476d956614a455745c7a7ea2cc2216c14f246d02462228440811f023c21685c7105a0244b9145c7a8863a32216c08f0802143c048c15b23c1023e048808f0aae15542cf88971e99093e294924881231be40488405011e1db4b91979300ea018412785a688330a7c0898ae4849f183c357869500fa3be40e38e8b0df61b1420c842d041a5d34049824e885b02a47358261085a15ba20cc9b3135226ac4d287b1139653544d14091811e071c3b686f90d5e1a5403e80910f7e1854a7f8e8b0df61b1470f8b19135638644dc84188123023c3b686f90d5e1a5403e81c71d161bec362809105621e7c2e38e8916311e7e4d589a31c3211fc92540918d5e071c3728e1f163226a44d589a30a5202422d2c5a515ae216456f476d8802143c77c8d6b02aa250c0ad814f0826112c04781c709821be474586fb0d5e185434a87bf0be639ac70f8ac9041a2004489424f917e093a394c0c903811b6606b87288413528c104421b84364c420a9c0cf02a50b960a382e48d47178c4aa46a1869254aa2e8c13d1f850ec61fd83b08aeb17642e8456d8c0252fa2adc32f1175146e0f888f089d712942ba42bf8cca0afa0a4c667029111ee2fd8bbe887f1a5c47242db9a4611ec6714287935226dc29589aa849f2db40bb4211860e093c238804f11ad023e761808f23c1047e50f924e811f1bec17c82db0d5a023c37c8695023e5b14042843f1d0d047e37c86951e3e047c04795c105b61b040d5812f09b25c8c287857d163201e41fe855b0422081c58a84eb22760a1c4dc888889d72c6470742879632373c143913a85b7023cae08401281e023c17c811f05b606aa17cc3572a85) (q (ReplayFast.packedGroup 6 0x34a23adcd891b5e2dd469045b590da1d6c2da8781800a5cda353c85f10ba439440545b58b6a21b43ad8d85181a1a9c1aa823d0d160aec69a896d23e20d243c093788b6b1e743e28689184e36ac25285b48ceb104c64e45b58d4e0aec6a986750b6a2d8a3cec5fd0d121d6c43686b106aa08f42fa896d0f7a14d42528f8d1b8a511c430815d0b8210343b5878b1eae61cc19b835b05720b3c66e879d0cea23e459f8bef05560a0446681fb18491e762fe8bff0f3a2df23dec5fd1a82305c3de811506920d941b890508f03217c33a81151c8620ba3b1c76307b51d6e43685050f025f74bf0835106b60dc40ae81a30dee1d6c34592f710ba1c1440d8d8529ca362240dc8ef069a2ea440d8dae91df480c84984c924111e0655a897f11de362460683650f0123be55a868b0dee21b4358895111de0dc44aa497f9baa1f140488daa92ab255484e898d22cd25562908365243125463ad89510a6a4d546ea8c2b0f3a2ea24a8c75b0f7a36aa489cd751b521d7468848f1972e2e2c5b788e582ca2dd246ecb3f05ba309245dc58d1ba522c620685330a32225e3f5937f3081222e6d785331a41216e63c853318a121661b18b50906f320c6c28dd5191636ac3318347058212941588dcd2fa261a2419c7ef1cc915662ac9206900b0aec1b197d48ff74164888817d218d1fbe10686c7002d1fa69f890f28f7b2e5c60b879d8556260a3c5c3552a811e0633785de8eb717f4a8c475186aa0a1218fc361063e4d12258c5331a3907663568087087605eca0c9313106a07cc25881d88de31bc44f7470b931a48222aac555240d1bc657f8f9503163dd236cc61f23bd19e612984388ce33e848218183217118a61ed94f715d1175e1b1835d150d171e2eb8c5304cd13e62e384f88c27319c27a8c5a89f332d427c8ccc8be317c427c84ef182117c65fd84f5180d0e161c290fa827317c409c85c88be304e489b45d9a16214fc86f45d59ac210f22e4d13f0a7a44ba2e3c4f509de3302221c44321e90e168d98385237d16f637892088a0713141f1850287e71654a28434587e60a7a10ac3450429168e27c84ef1491166e51c84f51459160e3ee8d488aff2ab43c0457ba98e271a2acd13d031a3f1a2aad13d031641d22a8ce9514910ea61d4859a8a2f30242778c1489bf137c27c84ef1721137e5c184f516f1134e2fe8dc4899f13e42ac445f8cda2f0a22dd1fd221614fc902444588b6111429f85412481116e89891390a7a44a2226c0771e8d112611d802c888b49242a19252888743dc1c190ea862f07a418b4441a27a495c29f9260885f1bd4903409d813a11243dd44059c9a295a1f9ca67000627e21e7c3cf21f90f7e33f8361057a561c93543cf9c5a45fa1e2c17b03550e6e024804f060d0dee582852915b10cb61ba94e8864f5a643c595e8856717ac23c884c855b0d841b38a86851b1aec4bf86b8836306c419481aa851306ec50441178cf20d8429589210c6e21742888705022d059e1af816684bb4c7c35c884b268e095658f8832843723cc1b0802481231c2c64d408f8a8e1c1c48f407da66e2e6a012c85d1241001e2958b04800300040039609004a1c7c2e780378df64ba2012c5550aae1be466c8ea7106e06ec1bd4007812200943568007000200dc34a93f90c2a1efc03e86c71d161b14b04821b04b60dcc12a835731361eec184820d1c4a474201bc091004a1ab400380012c12023c37c821b04b60d5c84e9543006d09562098289161d064e0c9904e825b1be40964091804a1ab400380012c12023c10d825d04b60d5c1aa954301221a54a09861731363a2c3dd8419041a26cc4d482ad1349024637c8091006d084630987ba806f111401b408f804a0004363821b2826000401286c706ae2a941aa9609000e4754047886c816b274c628406badee564405740378eb632e44a88a0e804b009401b87bf0dee000405a8255000e096c035851f073500de05a8025000e000414686f70dca0acc37b86951d16084418384d3006d0a3600080b5004a4fe4aaf8025000202d412a80070896130414683070a3e136480a909f21ba4f4489e42db879600b2159c25d279102d601280070002582405a82b30f3d02d600080b5004a0ace05e821a816b000412d9609004a001c18380b509ae3bb41088025000e0c1c26c80012c1202d4260851f2d72391a108c0050dee1b943578210851b0ca496092e906f900de02b832706b1009637d851f0002009400380370d5e1a54974825b00fa575c1ef40378dee00da12ac159270100960038001004a096c292825531361bdcb04924d1f8e2b4c8f0815b177504ee09d82db08fe32ca012c00700020a34012989b04b6147c22087ef0dee4782012c0df097e5a2c061851f00490a3637d8001000e147c20f825504b60acc15a920f1f8e40546f3857e84ab000410dd51f097e143a10ac5e306d9023e46e910280d714947e38e5912a205545dd40378b4a4982003c001080258a45b58413000e48dc005d45f2a3d001e01b8001080258a400587bf0dee10b45b5841301da0cec003846308ca133c0478e4b1c565e3444b8f5a800f1004b1487bf16d6104c03580ed08ee001a047c697265e160c14682b6800f001c37b82a50062230c2e387e923c501ae1e8861108e900de00084012c52002c2168037017a547c2874037812a06c2005c0010802) (ReplayFast.packedGroup 6 0x5c32135c1bb0b721df41358c3d17b22f9c5708c21067e1204479934084d716e43be81bb098e16e41a481bb15921be42dc877d0376381c1a4826b09e2149c47b8b9f09020c72135c1bb1c0e0d243e588f7090215243fb87f30f0623cc1358b9e91ef0d2454f8cd68f97123c09d924e8efb16e40dd86ad0efa2f64604851715c21f2c610477d9b7206ec532894a8b7314bc52789e0898f271c6538c4911ee12049b6431d86ba131c1c780990f2216e43c1831c898f1df43fb854b0992131ca84426baee202663d985e50902517c20384250132204c11c85f52bfe108c152826a9373123c4dc4ad59bf21522564cdbd153f05944fc4a658376298484e8a671c0e36f45328d6c94cf2e1c5cf8a658a4e1c4a530c1bb09e21c4c6a68d6d091233fa527c52f141f06ec1a4893093f30d748b749e183761a244f08bcf1796129427789ef9aba308a4f0c1bb02f20d844ebd47d17f9252e4e38c690e271c4c277894a93a7613c92349bf937e32bc2408d08937f11fca9249b9a4921b1c8fc49a98a5a11fc94e49858b1a4e1c97f86a28c7f11fc31f4983a3f2150c8864479930611e46774983891e1484924457786ea15da31dc5050c7525fe25285271031249e334988a8a331464622479d99ea370449f8dfc868731ac5c4879d1af5085610a86690cfe12cc63a8343172508560c88c731b4208545c848f7963e4d1c47b8c488b1f218442e892710c5158e2f0856289d7412c87e81891f4d0e2e7d0973f21e909fe6e081111a990996a2f9615115506e62c6836309d506de2fd82bb06920aac1b1887503f616442c793d32f021df43bd82330ed61e4c13f838b037206dc132497d8d1a1a0c6f9495586c60e3247cc8f9173d25460fd836305765e02491c6630cde3042489cc150dd22e5247ccb1d0dd23082478cda52eda34c2472d32510c6326a467d521119d008601097a491bb198c467cc3f0cde37f2458c0292bf1225e29b8ef5264a218c4c2488b8b2a3822441c0031a9105e619f836102f1216e8888fb502fe431a42cc1650d0120de2f18b548ea71d4c425482f8d1214d425289228f3b19fc1a14091869a02420b3c78702cd1e2619f983c8d4f0d8c15593da8b631a0c33194f305da4a94160835d0ef258821ecd2cb07b114660018ccc869f225c29988e4868b015401fc345069e00fc1ba85190aef4a4c32898bc8a330d141a7803f0a3215b61aa93488a33146414f8113105d14661a29847007f0d3c1a286af0ada146414f803f1b0a31b46c1833f1aea1a9cc2083770e3e1e1442d879d181900fe1a2834f0a320a7c2b686af007e322c55c858d0a9e31e435484a511062f442bb8377274a193442d45778b1a21645a884eba6f618c4bec403f853e044c6a983450d5e0d3c2b68519053e00fc34285fb0b1a15dc1bb93a50c9a16c40b282c106ba61043c387850f12203c3bd87df264a13aa2d8c0bd213a4e3c42d8cd3054a305c2f286692bf915de2c6833f0b6215dc0b287870f0a1e24407877b0fbe4c94160835d09d70c0c275862a807f0cfc6e68da9094a05941ae8837007e1c7c84e8cda90b717d4a2f909d04720d5c20d97070ebb4abcb1c45198ada0d3c28c8d8518da360c6ba8165053e0cfcc20835d0d021e1494b86a71b021e743c78239181a0e341ab94848a33146414f811318bd14662b6875d094a059414f833f10b614644588d1c8a3305942528519022633ea42dc4a51a361284299840d28dd1466299840d0a311d763ae829e906f1af45d1475d8226350228cc51927861d72417cd351aa607bc67d8d5116fa1d742c6880d10372084be0456d8ada36146368345067e0b04158837711ea2e2a2b6c3450d2615b415893a5053e0d6c0898c5f053e044c19f8577252e1e3c6a9829f02262df4155838c8b6331e419f882e8adb0d14349860f0b620ddc14f856d0226206c19f882f0a6633ea2d8c2b1068915b608985b1105e129462f85770ada1e2499288f0905f31e46d586bd172d16c619f8c5e8adb05941af8231307a4a843c385b1081a3474155856c8ebf0cfc35ec2c111e912ae4be84aa8d4f31b46c182dd171515de5c2888a89570594b9586bc888f0aec255434f868a111c1ba829f069e36146ea8dab0aee373435397dd184d1a9e2a786a5094a1d7c971434f868a111c1ba8837069e3744bee829f0b1a153c6d786a91b1212944418c2a869f20dc14f8345088e0dd454785e30cc60d3cbee885a869f0d3c4298851101e1f7c353882e906f0d14223857786ea15da3adcc990a41111e1a28447191e299441b8ba906ee2a3c6d78165112e1d6a41bc29f1baa4ec427d8dd0888f0d14223837714ca0a7c41b8a8f053e15dc46746bd8d6e212c9a381650a2a144c2e0863d0d79233e2f186630d6e214c407885122e620ba223c34514ca0a7c331844719162d442f186b710a6203c27d8f071571111e14f8663088e361441b8dab094a1a0c1ad956c888f0a7c33185e30d6e212c9a392970582111a417c5e30cc6244c6c18ca11a351d6e417875a888f222c0b293e30d7a2e2c2e0844691174f8c5cb485b981a305c6508bee905f222c6c4481b90b631b23dec8dd17a11e763ef86a78b1a57b22dac411081e5dd21a2c3450b6a299c5208a610bfa1e742da8a6114ce17f452089e10632293c34486d7094a0aec3538a30868b16d41a2479d949e233cbf045b58b6a)))) (q (q (ReplayFast.packedGroup 6 0x4d46be89bf049e343209ac5c308f2345c695826b196102661a285210122123c04c89bf0df6493204cc3450a4252ec42588510fbe19bc04881bb069249b418482bb0d223bf42528cd5026a3452048c34500d22a3c1ba835903760d24290910b0dda46d2034c069012205845ec809918820d345708c2111ba12aa0b0c099012201a4620834d182a05845fc8c212eda4c9442a88cf0d71058604c8345037602440348c1518820d340b086b11b7230f41ed88570e1205e484e8b4482f30aacbf7416198822f9c49f8c20826b14b41594069812202641a281bb069201a46bf8da5297619bc429885510ae204c383870902c212ac2a48c77026a33446cf847f1a1e1ac46dc823d213a17dc92d8b951b3261146d141359b4a0acc6878135072a095c5ca416181320d1404880691b4a52ec4259297069236e40dd84f102c20d6463b9699172a1bdc0bc81b682c3024404c834509e201a46d28db90376367c0db8161122506de6cf86f70a420854668406981320d1404880690a4e370ca5d88510fbe49b46e041618d624272034c099068a02441a481bb036e52ec42a870728d21e7414080990bee058411e8345012206dca5d86b100d2496c4258b1f0cde25f41a184a5057620621a1c8f91b7901a637b81bb29762154383854910964d1c37f95c723520d0cbb68d2d16ee187c03443439a3211fc6de4281868a02446dc81610d62427453041b7812202641a281bb1b8605841a48343178a06dc67b94150fd61c24bd9838e836f08f46e18999132a1ac42fb82811a62496c6fd8df50d1a06da140c1bb05025db21a1c0910132370c1a281bb068633dc1358dfa8687024404c8dc30d620d146dc81bb213a23c4140d3470fe251a46fe416181320d14048834906b205842788527138e370ca5d884b252e5a645cf828106b236e437b81799e3242720b0c09906b20d242de413586c6538a048c099068a04d4570809102c205e41a6882f17ba543c425821b963e326a0bccbe50742307a048c13501322b846098091181505861a2813502c20d344178901183505863448099068a04d457081790d6206ec4838903183e12946ae87f12536152427b8c5517ee17dc11e867524b630ec5a1836512764c1c61a84d3288e218423781fb0b220584207876b25b505e618f81791816086c5e6417982f220bc1a18bce82f32f5c0bc8c1e86871a241b088fb0fc616ac42e870524b90c7e19f834d17ad04d604c8345037604d418f852f0a56331c29086f70f8a085689e831d0c8504d610a823d0d6202641a285f7063e14ac297898d1afa19d492d866f171235dc3e2836702690c7e5078344842b0d2404c8359042a0a06290842e842b02641a483590dea1c2c78b8f19213a02641a286f506b20d2414088f3068614ac10a42818a5e482204cc099007d0956347825484cb017ca2542558c0e25420f1c5052211058e19f821a827719fc15e8361122e3d9204cc163027630f404c81bb184230541358be709122fe42638b45055618042f98ae10d5a08f492d851706c630dc94d81fb0fee1fcc3b5931d05021704404413b82c604ec6de8d9f0a4e06ec3898d6c8277058c09d81bb0132078c5ca82ab06920aec1ca87930ee61f0c69f41e3929a02b41b8826506e202b46bf84f11a1e11fc2ff840d0a921fdc3f987b9263a1164b1580ab02ba06bc0d9814b026d04ee1a48163037604ec12a81e304d62d9c1558691072a1e4c3ef89fd19e909ae2938481096d078e0dd8b9f19ae179424081e284ab04ec0b180990376095429384890e2629842f981bb0d5a08f492d8a67128225146b3897d036d095609d81631b7202645cf895f12c2095429684f108261a440db8db70c224bea0f1d87b03c509560b181bb0e26353209dc34902c6026405683710486095418f852702761864979874504c904ee09d826a863f0dc40568963063e13c4132c35504c90c7e66b8481069206ec2a487fd0e120e5415292f304d726e43e5425582c602642638a6082c702640dd826b15c2058c6078c0b0bfa09545f5831f16760d9c155886512410c7e97982a5098e2f6c2f2831e82c709ac570868902c6306c2528d5d0fe24a6c2778c0487432394a0a416384d62b8404c81bb0bfa3b9c43088630ed61c1c1d0858f09a6511c637929b0a92058c0b085c1081e13cc27b84830b7223b44748b3506ce0aac67982808b733b9c43187070b1e4a6c27785fd288e170424488610ed61ab42f9836517d22ce411e82ab0502496c0fd8c028b1f06ec59e836713ad0e8677388630e0e218440985fd04d62b8404c81bb07421224637946917c617cc33a8bf487430dc42fe836507424bcc15295ff17ba131e2f9867487432b845f6911908fe0e84909426b83760d2413587c5126109ae5278349013217f4507852b131a131c2fe826a898f2e2412b95a6863f120456a426b8556569a04cc1bb04d6026460a8c771afe0d2454f409984d623cc2fe85b901322f345708bdb1816163c36e409983760d243be83490bfa06ec15e8e07098e0c7c6638b890132218469748f3981e31c46bc87c50692086a2dcc26b0bfa16e45e68ae118160cfc479885d0db916e60dd83490b721df6a63893084ab11fc2a487f30fe24c7412a45b9869217f413581bb057a381c2638413063e517c5c4431f8a56059418f44c783760d841a485fd131a499c9a2431d9286) (q (ReplayFast.packedGroup 6 0x21c0838ef91ad652bc15b9595050a00a42cb96572b3e38f2009c271022a002c34a80850df600ec37780730b8a174c098824d0da6384c3248087002509c608a800b0d2a0214184803b2f6d045637d86c70d861afc138811506ea1b94005869506121abc1a48ee90f75045613886fb0d8e002c34a8085007601cc0d0830906920e2c82191b71ff243d4b8581151bc206ec2288cfa80e70ac4c4d869527ae01cc77c914884e31bec363800b0d2a021401d81e38612078a130c3092f6d093618484eb04b60f3a125c309040f0d248da41e38692077685c904302fa43d2083c69515561392042c127024a550c08340698a7e14f4883403b8016626c34a86af00761efc30a929306b606640cf819d061201a437d95c704ca58bcae482712cd656fc27184e507a2191c32e8659095e081c2d381e30da60cec04281dd063a117404b85dd0476232a0eec33b0c2a418423881dd04c2474485a8ceb04960aac13a8c0517a660d45f0424b8db22d020f1c6c7049501a6005803b0f7e0664184819d033e1a54949861531361abc03495c72c5e5724adf84e309ca0f4432386590b4e093413886d30676078a138c5f3063a328a126c6c70d86092e28e9061086e10c42b3806c836f0fd424b4085979e306460d8b3d2762307201dc1b700161a54357830900760dd40cc819d0dca1becb3595bf09ca196410a824b236a1b1412680e3015239ac214808523b90936b3597b4849706dc01d83750df6002c0ce95bf042a1a5427286592cd60994372819906121abc36386c30a3a19c421e80890476232210ad757067e2f245e98bd51796272c5e741b780161a54357803b06ea06640ce86e5061201a4b3595bf09ca06dc1a4865903c71b14363966b23ba5ed404280e30cf202a2042d04b211a02148eb41b7869246d428e8671236646dc8459043086e021601e842680d30c241ac83490a3e46d201dc30900161a5437785cf0d5e00ecae481b70d8e1b0410a8069032a0214bda41b7ab92002cc4d95c70d2a1bbc2e985c500d20654042826c80d31a541588271229100ee005869502bd002e01f81b7068a01a4005803b0dda00240f191e2848b06eca6e400b801600fc0dbc1bb007604d618485f10a0a43ea005c069007e58bc1258135067e0cec01d86af001606dc9a495c706ea550438f8c8703b308f42fa8aad1c2a17720dbcbd5179a2f3c5e383b917a5002e034803f026a0cfc01d800b06ea2f545e68bcf17961a0ca03896a801700fc01d85f12bc21bb48eb800b032e01a41588135067606dcb4e82450ca249bc01441b7807e58bc12586bf001601a41588135067659ac2f986ed04ca0cfc01d86af036e25c4b0a934902e223acc5e88a12b8e00b4328865d0afe10ec0ec83f90749002e03482b1007e58bc1258135067e0cec01d824d08261854246969d039a194400583330c662f545998ab903722f4a126c78b036d092e09a834d067600fc01d8069063e304c1ba96152692307c15882011686149c2848c34826b04d437d8281007d04d601f86fb026a1b1c01d95e10dda17c48eb424184d6064209ac03f037600ec09a86ed2bc217c48d94203a2a23fc20f1cc1b0a4e303a042c0e3010a07340a581b2836f2f4c5e68bc909122f3a09ac5f103c503a6126843c807701a401d830901d20d140dd91032bb651ac0cc81972c5e5afc10395c723c64614023820280771bec01d803f03760d240bc403b826a1bec1aa8069007603a401f81350df61b1c3608199032e1c7c158962f0dda1abc458859700522c0410286e1048209140db91dc848b262c830848b07ad0906ae3824b054506de1208279040504d603480e9281a00fc3768199056257841a4966b236e46b48d9908b208606dc69d81151a7a34e433482ff2f3503a6034830901d20d1400485051a76476a074c309069201a4357803f037603a487a86fb0d8204d4371871f307e1b1cbdb41358d8e06b494f97b681d30c2401d80690d5e578407483750dc61b9412283590e3e1b1c36082152f6a038c73581cd082604d2122d66b01d206740cf806906ea0ddcaf0830900760d241229061236a10dc3384245869246dc8d99043036e080c69d81152606316a074c2652bc20c2401d80690d5e0acc12280e90d8e5ed407181cd029604d40d984130c2a239c7354135a71604d2074c15f0dc203a2159d29f02a235cc0d94183a09e42fc0c18faa848b59ac37695e1069242e482191b3022a160caa081650c2508560a8942081d30d6455182450cb60b3c64c403b807600fa048c16108ee1114363910d0a7a442201dc1bb01d200ec048848f137e085437691d482c344a43639106807706ec034803b012302440dd834905021bb40b04281837605e60bc82578d8e026210ac48f137e44ba074c1bb01220d24034830901d2058400496bf28d6576c6ca8375171e0b746384161ae66578418e81350d8e46dcbbd91b2826b47748eb853d23a103a6034809103760d24074803b8612002493d81912bc200ea074c16102f257840748309026a06748db81b7861246cc264908a826b0c2409a8527236d04d618491ad026a46ca0bcc30921e9058636380992bc20584074d3a506ee02f40748693039a57244a183e682c30c240b0819d23ba0c248eb84c92119058618491dd0a4e47048eb813589ea0d8c5ce4099861243f2048c3450376024404c8521091e) (ReplayFast.packedGroup 6 0xfe6138865e87cf0894a7b43df84e2185499643d9afba002a1ebc6b500150f3e0fd90e887932d245b980f716d10ee6583847d15c50e965578adb01ee2b421d1c36b14bd028eb0a80a28743556ca174395a65610aa1c5c5fb1bb50e160888a3c868726741a589b4865b4bfcc16431f8bfa18245124315869a5f92185d4a913e504ee19e813a85670cf44fc429b8b420f62006c0c70019045e1a0811685270cf41ef427b8bca0c2a13bc1470c8909d62998ca884e3378c95c8f5082270a7c0898261868a2b92123c3611401089671489b50682267a10fc52f0a6224aa08dc4b902350866032805f0931085600e806102410846aa88834840754e43094201843238c410041ddaa6217420c9c6631309060e560818282ff0fd40bf41878ff60a6c13b903a8307446c82e817d219106060c88d3b286105fe21b963682e3087cba840e981d22af20b0c0010a0904961128d01031a06047c1409b8136216a074c165160d02ce07486708147091c0b8802c81430584101406d8cfe57c434f4047a54e01b2005c309001500863a38190802704940ee400b80260084051936b00160284b1795bf01660654271804707a2165c102915f1cc6423a023c00b002600842fa80a12b7e02cc0ca84e304ea065c05194e926d61c7cae4962f0d5a00a42cb83d50d2e1eec10895c725b2011a059c00b002600842fa80a12b7e028c05982652b9258bca74936b10da0c54b50812f036609d4b6286cb086e05be8f191db0a7a4752059c76f0565028e01080130bea002c050819d2b7e09d4365851d0d9a59ac0cc819f0982060c12d843702dd0286010801301420d5411e896d03260e22050c00b0026028434a989b28d60214881821503760a7c0898d510f7a354cbef8b7c8143004c955886c8137026ca6990b0813706040c68f868077440c85f817f1f5500860098021253e026c01d81950142096c0c140a18142008401d819d032a5502050c013016500ee010929f0075008600991e1030e026c01080a304b6002c0098315032e1304291841f209e423c7d580a11ff9061e010809b001609ecae3960906e261ccb0a942302e209c2051d66b0041015e06b96f08043008401dc09b0026064a010c00b013600ec02b83590362096c0c3802101460dc459b41878026599c67340a38092550c042802109c6193434b8293015a09843ad403b802647840058013063e4fe405195292a86021427191bb0ca2193401d8ab524de04e42908371030e4cb218fc00b0136004caa180850ca246ec01d8ab524de04e41b895b2862b004c0c14021aa860214271864d08ce00820c9c2150326096c8dd416fa3aa478c06c90bf211e05bc7fe427b80760e2a138c6510501064e0c99102842b440c0c5904e8137004c005809b065a02ce1ac834281370c54ae480130016130404d819503321dbc0cb91e3230a423c8e3904f1ffa2094065827b0e761c9c05994ef089602ec8ea409b81360d6418a95c92c5e0994009800b23c642fc8c2821505662a8c0c186510cba0e1210acf052b9213040ce819f211e3ff4065816f23aa0c7404a80bb04e24cb20b7c0f508a255a43928739055220948ed9543209d026e18a962f04ca004c005838b007608540ca8199032e05c40b7961524de026c3288299063e011a10ac21506290e2e00991ba868700ec8dd43158716004c1a183148717004c00584c1220642fc0bf817d1f56413c8f09351253e550c8ea908f027205048ed4385ab82377cb5043439dda0c3210ac0132cd6147c10a431580260e220c7d70b031d0a6e73681852161063e18a8e811f32063c81d4277830240aa10ad07521ba061490340e581ca46720c3c4610c35028e32386550c9e1964c1f4047a3c6028c023918b22ae09f47fb40e5a3263fdc8c78d5f216d02a607280a881d303a40c3818f204503a67b581851efd02a607480a8824f25ec84640a38536028c5d540e781ce24d2092c21503165f8a010c1250042049a0b0c27702c101a6abb80691305093635889cc820f0934083431f805a22fc64a42db87360b6c183428189c6013c46442798006317213ac6410c8e1392138c46109c5092e86b8fbf02fe44c20dbc4d727b1038607081b6831306241254225a212089486142618056009c1ea8077024506de23181b684af1144804424d8de209342a0853d1f22063c81942118aae0842126c0910a8655da125ce17220d041e0838e27074508960bf8fae842b408c0c0902c82c309ec7f3401380261be2083d053020e05820f1c3651ab1076638f81d8831306240c0818b204d062685381852061041e0c48fac80770d2418f40138076078c1848107037643f437d800b00261a5494986150d5e1b0c35f824d0026002c37d851d08261afc0f18695020e06ec04283090c2a00ecc4d86af0fde10ec21b880129aa1c7c70e83c9186208946ff8b410322301461984bb185d078e005869500264a4c30a87bf00761abc37d808503c6098412586c10d8a1c7c70f41e38d2a185435786c30d7e09343638695010a078a039c58d0b2a2eb2009c03b00261bec184810700e60dd40dd82152e6501ce00986fb0076002cc4d8073025e041c0dd8257020e0c2422184bf2b66143c7028385022b14f487f4107a5520a7a009c03b0016626c34a86af0df6021408a827100260dd437281a3020e1b04362824d8e3e1eea083d6271c26))) (q (ReplayFast.packedGroup 6 0xa6413e88d4841710dc8d24057886e10ec8ce8057231d07468bc918e808b5ae4820403980ea01c403c91851122088c1159157228646ac0e8962f21e600e41f583ef233a0fec8c98045083e469421d918f1ca60e641d687a10f361d943d18b8d078609cc225968b0e2d01168ce822b07d6088c8a1807100f201d44489157041601c4aca90b7098a035c01a80450e061c84b52866087f74614b1790f307de467406b822b00720fac1119143006a01c403c80751122455c022820b07f61c343aa85732dae46ac8a19719231d15ce8c28223045600e48d291ab0ae610ec6f84573a30a08ac01c83eb0446450c01a807100f201d44489157008a58bc87983ef233a035c10583fb0e1a1d54b4382d300165b9c2afc54123510fee09f8147028642248d096c120810fbe01c80790cad0fae8d583ef07d646744b3918e80734614b17810d007246a2086cf9f21e603443f4818d2d56461a01cd185045646ac01c83ef07d60f948ce918f23265a0c8d240398416461411591ab00e201e403a889122ae01141119143006a58bc8798f9f019e0fec8d080390abe1c349d78571216e068cb5c9089021a41022b8d65b1f3d157e87984c5827e050c0fe90888073462c1b1803887f7051c1f8853f2dcd00e68c5807100f201d4448915700720bfc8444039841601c403c8075112208ac111914322ae074401a962f21e63e7c8c583fb1fee06843f48039028607f679290408073082c038807900ea224411582232286455c0e880352c5e43cc8c583fb1fee068485b91a9019e46ac01c874d0e3a07042af853f0a82107c8d0969f233900e602287610e2256e40fe83f1232615c401c91a087f7033c8ab8045235601fc13e96a70e4a1d840fe82ff0ae215cc84480392342051c47e43c1abbe4102069c65701a5046e82083dd08020fec1fa91a1231e1dd48c981450732114c26283c10f4a1cb408c811b0d370b4c00543258d3e3fdc0a581c7039a1a6c0ca91a901c603ac7cf80d3233a0c948d2841f0a391a7e0a592e08d3703ec7a4468da58e02c211ac14302fa08d233cc103032a523a33ac321232519c6b5c90b68cd7003cb588ff7083e5b12085c10b30451986b628ff68cbf363c3a4465b81ae03248ce80151fed196609f8143211216fc820407780ee195eaee91a48c9b03f404397dd02f5191634d8fd48c73150c8ec46338a8214fc8e7461b8c224cbc21393292ea1181e0b296408b9f0d6c2e745f99166212445b45898c0e07ec9764105820a4b4a12fc58d0b12325a054c25f015107760ee882484c3012c8b441ef99be078e49b862d18be09846ac81e315ca28c41ba800b0c3600fa0f1c1e316fa07bc1558d5283df355c0f7829f0cc618cc2fc86b68c67355c14f862d18be078c5be885310ae204c384895506962ffc40a8d4f2eee354a130c6d515ca28c400582612e42355a130cae50c5a317c3458a310016078c5be88151a9e19ac9a741e383c628c40058ae483c718b462f81e31ab253ac34a826083c718b462f86330daa1bd428f8ae506e2078c90c46338c5a317c8b087808c5b18b46ac8d5326f221743c18a3130823502316cae51aa60d14c4d8b7d0d7a0cfc5184167868208c448c862d0c621dfc0b3461b8d2a238a22fc34108bd17c62a287f70fe6204c98e88ff2bdd173e0ae890487e70fccb114519999a2b142e78cd10a32282c00585f12e4214822f8c00b0e1e334466486f524c214ac66345dd9852446a2edc1992fc1058e29581628bab14ac4f745cf8b9e2b122e8c4470f25173e505800b0b9e1ad462245cf9996173c19f86bd16c1173e2e78cc90c2e0ddc1ae85f51416002c19f81bb06ae44148d68ba52af9173e66785d116c2185c1bb835d0b9d174666783410d7a332a2e7c3410cc61a1416094f30ef21e4411c937306011716aa6939280b311fc02c45578aae273a2e1c5e310e10bce132800b174a4b54ae381510c320bbc179865711ae09222e0c6891f1a14d42528ac688931a2c3488a4c80db19a41b2806c80e701cc83d8bb70b2a2ee2039cbb100e62eba0d6c23f0891030e0d581ad06ee030a2dec35d140909d61df827489d30014bb4428391563494016422d845a174c2ed84e9050516e64418c5c8b5727fc50081b91571169e51b8a39037228d22d0d71713d1014e2c3858d00a508461ab86ad2fc215a42bf81d9042256522cbc30f10691646a88800a84235bf4108457faa3e5c4c2bf458f8fd64dfc3c44583867e42922bfd59b106915d61aa97630bea08f4a9f97c710ee088603882211641063e0c781868acf27444e189bb2bb2565c4e2455b8c7227c22abc9c101ee26ea299c1b91445145e5248a2d01ee27d2284cabf165a03dc57644f7902a2942138c165157d039e13880e6849b09c412641b784e206da054c271015113ce13885d4862f09c418b409d84e20272278c27116d913ae1388e1a84a309c4128426384e2098a26ec2710f75134e1388e0a898f09c446d429784e20a5a25dc27112e912e61388574896f09c4330448d84e221aa124c27104910e76138839c891709c4c0d448384e24cb2049c271012511f6138888c88f309c484e408984e20222085c2710215119e13896b288c709c426e410584e2041222ec2710e65110e13895c4887b09c421e443984e210e2217c2710ab504061388100885709c497d442984e24b22213c2710bb9) (q (ReplayFast.packedGroup 6 0x5ae482080d103165c2c8c391a9233a15040b08b0c8073057400a91a1001e196401c918502b600f484480f50a0a143c8bc967b098210048c79193013e04ac8ce839901821cec22587a72da50106260850480733e7c00a91a1007a00e4844403d802a46840a7800f0832143c20095bc8073003c32c850509822222019d0132ad100568d4853f0832003e0078ff7008246740708015234200cc84491a9099200f4879853f00723e7c067919309c60f8c01f8276808300548d083ed007a43cc2a180391f3e033c01990892352132413b810d230900e600a91a1007a43cc01c919d0a86010201cc00f1fee00e400a91a100664224265919304162472020c0410073003c7fb96c500721cfc3c6873b002a468401e90f30066422409f8043234a46a402b853f00b613fa01cc00f1fee036c00a91a10066422401e90f3007201ec1548825105a462c8c282ff01de410485b91572d5a4adc49c883e80f700548d080332112003c7fb803d21e6069485b82e52351005603d803d21e656f40078ff70072005203dc00f1fee00e403d919d002b00540ad918480f700f48798033211204fc0078ff70072035c03d9041235246140ad80af104a1cec39a87a90e92070406880db0cd619d2057c033211201ec820803d21e6035c8c2815b235204fc26084cd007e464c0e083f70cbd01ee8d4867102aa00f48798033211204fc03d8f9f02a61c6c2608421121a463a03dc0332112003c7fb803d21e600e406d8ddd06420ff48c9918f099a5b0c1f4882c806707f48d4803d21e6043c01980d7019e46747cf896700f646843ba853f03c501ee01e90f30072053c32d40338066003c7fb81a1216e00f4879817d028646a40d3803903820c3429f8541029a468400a919c806700f48798143021e003c7fb91a9034242dc3a5874d0e5a1f64239803323421dd429f9539234a140c8c996d7083e10ec38d8f9e8067003c7fb81a1216e00f4879872d08e646a401c814f002a46742a08cde801f02d4260803d21e600cc85b807b234a5ae48208143001e03248d480d32112209439b8735275e1d240e08541015d034e03d8033216e00f401c81a32b860c3205ad1a9068a00cc85b807b007a43cc8d2800f0a824674b858f9f001a112c229852d0a62464c526946b1c1901ee8d4803d21e646840a3800f0a7e1ca43a687d9016a0fb403d40b5807a43cc00791a1028e14fc394874b275e00cc85b91a5019202be8ce970b24fe3e7a03dc4ff008313041a2400f806642dc01e90f3234a003c84481a3231646a402091a10a7e00fc260807b233a5c2c086830c80f714fc0a3845107da13fc3ea87d90fda0a8429d4041806642dc00790892352068c8c5804b0016001401e90f3234a02ac792904101a2062cb859187233a1504228803f09b61354a74879f065602d2007c00b000a00f487991a5006642dc06480ab1dca04a48c2810d010e5c2c8ce804123425ae4820818b230e46a40d8800f0a82122c8c984d7007d010601990b7007a43cc8d29185021a5c2c8ce813f0016001401c854307da00fc26084ff0faa1cd44129041256e5aac16f8e7c806702ac01e815d03563c940199089208203cc01e90f30286057459380c9008255a439087492352070411a853f233a468408d9428808300f487990410286057459380332112032402081c1235208d4229853f233a464c8d083f51b15010601e90410e964ebc22590f3235208d4229919d232646940bf857080674104079803d21e6050c019815d164e01ec04180c9008202ac09481a906b602bc3a4874f0e421cd43a080b1105a05ac30686910582034c1189780815f4104079803d21e6050c0ae8b2700f6020c06481c1015e1c943a180b102d605b406c87370e5a11cc193985081b301ec118860d02ba02ac01e812903520d6c07990f3028600cc04180c9008220b434882c12e6220f4398978101a7130422581f703f24d6438083dd077a0e5c1e99192815f00f4879904102860574593872f0e7211ccc28882d09de0b4c26091a10a16461203dc03d00f6057405581aa80f73c9401e815d164e43cc82081430ad646a411a853f233a10b48d0403d807a46a203bc00b0aad01160058a7c807b0c9484480391dca00f48d08159008a3fdc02480dd002a067c190807b233a462c8c983fd099a463cb6187ad0e7e20948c2904105fe3d247b39157004e0404b0c86970a09011601e91a1064a422402284c1099a464c1fb937c808b02ac022803d234201dc04fc40107fa0fdc0724077864a422402290b7007a46840ac803900ee01ec04a80c5233a1144ab487250e7220941e0407780be4e32022c03d234201140cb8ff700ee467422880d9007a46840ac8325211200e409e80f1001e464c02783f706425b847cf96cb0e4a1ce409584c1287d01de0cc918b007a46840ac8325211200e407584011bee0bfc8ab403d864a422426480d3216e065c0cc8ff7028205440ab9041104a00f439b873b233a4ebc393809f00ee3e7a04fd18b211200e403f80c72d9602bc17f844b04e6455c226841f013e0804005414181a642dcb9c827c81a70c9484484c902824674192908901ea0aa439b872d01d6057427695c925ca034c82095a1234a1dd414cc4311a050506264853d028109f60cc918b032e3fdc1929089099213b401c904101e200f48ce80eb023601ec6fb826122ae) (ReplayFast.packedGroup 6 0x371c4bb82650982012402580b91c22003c026801d0036012402588bd0832230445c8175114e16340fd916d21ce42147f690b308fe4f4200fc6f9001e013c00e801b003e012401882db04c2000453c892e80630994018801500c2017c0318065007626440c3403b803a5a24130403180c20074090803100c2018c2cb4031801e0054027801d0036007c024800b05b629e4457400f80c2017c0e6800f043217cc018803b0dfa007400d97a904c222f400080af0da500c6030805f0062003c00e801b038a026c057c175034d026e018821900be019424b8413001e17cc057848d114e22d445e806100c6026c4628015035214bc01d96f90f2e22a2057c031116a22f4030806300be019404d88c5002a06a4773885d263a22b405788b68137017c03280d3092d00c601d801500c2017c031806500165834bee8990801f018402f806300ca003c01888bd1322026a018c00f0062007400d817b013700ecb06403180be019424b800f01a600ec23b801500c2013402480631186231445685e30bfa0d1c1b680310d32229a007c21900be019424b83df00765f7402f8065092e1bdc00a86b10432002c45e8479001d00ee00a806100be013c024806300ca00ec04d84970432104c073800b19d2034cb87847513220ca415b81230dee063c0e1970b1559070e00a805f0ab220fc1758388831f063c2aa412380be018c03284970076039c030801513222bcc06995890015039e9f6803a813700ec030805f038500ee132801b002a07e478480e703ae017c03284970432048c732809b273e00ea0fcc0e7002a017c0328215041a5a4c24b8e3f0247013c024898b0ded039e09180e6834f005400d8f09034d048e030801d08d204840fe40e78d5a075c00a8061003a048c00581f90bea07f410682532582039a0fec1f9002a006c78486c71cc9075e1ad81d683f3005400b8e3b086e5a4a0ebc049009606ac23b801500c2007403297e1024622a40eb953f174e57743f741d7802a0d2445e806100be018c03288c32b5a178c3378853102657bc45380b90bbe2312007c00f114d05664a48159125d07560dd867a83a3013c0259123210244cc33d93c08383005410f81a8836306ec5ef41a9807e10620d3c215106506961aa8336834717f431241a18d124ffa05cc3730172173423e419f84ae48ba0bfcdcb0cfe17120bec04f0092012c84a84511fa505ce024804f060e22ba0acc3bf1301055e34e923082ab018402f806300ca371c294815712b2257423f858d02a9055e4bb895282ab013c024923308a6403200ac06100be07340ac8157113a1ab402f801f00c605cc2fa801502aa21dc368838901520ada0aac893113605542ab81b9111e25dc37c415582b2055471b837110d102a611c826904de0a44054417390d205cc43c833b1c6e05644bb8377111e0b742ab417382ae0d5444e415984ca5ea4434415790d2055c44986b302b2155c379800e82b3056443c88871126178c0ab88a5009a154c990887e82b3224c0ab88a526f22174382845f1101055e449889b12ee223c0ab81b90aad055e44d8977111e17ec02680490c2e08e4a6b82a3054a0dcc45d834110f1055602680490c2e265c0aa8868801f017c03182730556003a0aac06100be0124025806300ca26440d541538bfe58020a6c5292729050e349846c82831a3c4b7413f8212380c0b9413d827a54a40a7972329fd04f6a7f9723095e191ca7f932f0d2e1844c38813d08d6535461c85cb115607542b79818827b195432394ff265e1844c0c8943082617bc23a8427052a186a095c36306ba2d6208dc4f50a4e12944938eff0ecd043e2e88954821b466c8cf853d234d0416363800881e3167c03984df2402467c1c1921681cb146c1ab845c806f185401b84fb151e0ddc05f80ad01ca2ef46528ded2a0e0b72072ca8f06ee02fc05680e5068204140788b8f12ae53da082c3411ac60b745c040f18cda127495240e598e2319464580b109de18ea03dc35d05820d04c20816500f5034620980d081c30e443ca879110261e0c38c862281b71a143328caa81b3001430e83f881af17dc11d842681a70124027839b13160862068c5f7084d02fe15780be819f0eec23b8801168d032634782ab26d2162440685b3103503062c39848817f1bec9fc8344816b56b422388508163149c63f40af8a4e181a056c375151d027e0e38244811b1f245da407f954e002c4f4407b863618bc0b4406f8b7e134c272406b87ea574202dc1bb0831015e05e8371015a585405183cb1bd5010e1a997630bea5f74bf093ed085d00f608284db294d00e637d9356805f17ac017401580c2018c187400f856e003600690f3001e071a006c00d233a003c8d485410831003600a91a1036a00341c484012865003600a91a10802143c8d2800d007a003c01c90b7134210d400a91a10802010c7cf81b51dca01bc0ad830d0652015c7fb808d0bce119414b80be801b00548d0841f001a075c7fb400d80863e7c01c90b7002a4684007800d21125a8c081814f1f9246a4260919308a65b2c3928799076e0742006c0431f3e01fc20f8015234200e485b96b92082033c01e800f0cb203c400684c102561cec39380b108963be4248400d8802141c226844b0019015e682806a8087469401e8039216e003cb85919d0abe26aa01ec039216e00548d0800f234a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a140dc8c43197a08c4160819e80bf32fc561989b16be0aac0be801d0a52466425f805f23a505f68958529003905ee005831881ab199433f8361067a0af409d82930b5a245c0c381470f1e20e40f0838d18c603542cc828a82e7002c504415788161204211401d9a92055c6a6817316f62b8cc4d801c82af055c2dc417382ae05cc13c8d4c82e709cc0c78ae282af28bc6a4817b1a9a055c5bd8173102a350cab88d4682f705f40b9415986ea49ba0abca2f15c6002c2b48351001500760d387dd02ae063c0ac801d18b9055e3ee8d331a96198c2d8988b18ba20ec382815702f5069e3498f1f031d00766a48d47313614141bb8d450b1a0d7400e4159a2c205620c7cd4716f635240d38c5d06ea0ac40c741a79a8e2dec3af8a2e833f25ccbc0418f837235120c3c2bd06c20cf453182d882f732dc2b0940a80870014bee951106ea010a0abc1571a9a05ec0bed7dd06ea2b8a0abc15702f728bc0b9c00b15c5055e36a97dd15c635341b88b7b102a350c11e86b10d16078c0ab81eb10c2204c6a385e10ca60aac6a281530e2a33e20abc1571ab6352a0abcd4b03c62b8c28f8a2f02ae3174bf083512fba06649c441578ea6055a0acc00b145d055e6a595211a9105565408a7d100629c205ac35b016904f61e8813c824726c409589b50246212c58f803926f226da095c039136e10640aa85570256268c298836f267e217c3ef89b30cfe25ac4d2412b936600e44db81550aae182c0ab841906de4d1442f87df0256267433f8c6324da161c4d394ff007226dc4d781550aae04ac4ce836f2662217c3bd84b482ab055473a415780720a1a0aac03906aa4b9c4d689b106aa00e44db83650bea090c95e89b2827f0d6cc5e412baa2200e437c41238d6651cc4d68123102a0f9c4d241238d6626741a194b88127024c2754121809a110a01cc9b1134a106416a8e750c2a106400481210aae4d2401c934d0d8a09344d984130f61048630a84190c020aac4d996551082204caff84831341039e0a387da801f003c09f40d9801e036202bc00f00ad039600781ac81c3003c14140a3801e028a06bc00f0b09034e0078da6819f003c71c40c9801e39e205cc00f1b0d02be00781fe8137003c46f4075801e1872039c00f2d41019600788d080c7003c45f4061801e10ba02fc00f1045013e00788aa809b003c450402d801e00b2025c2d30612149437d91e0809313cc21c8444807f18cc31c91d2807700ec90a8543242500ee29f82fa8063590c28a840b0a31006e37d8015802a0ac41ad837506ee183c349800b0d5e003c2fa83570a36039400d803b2e9200c4466403b801e104c92d80d700630f340d6401b80362d2462c8c51055606ec1c987930fbe5954625401b8ebe0f2200ac0150bf60f5c00586af003611a42fa835704125d9c018833f0ebe00ec02480f7003e00fc0dd862c803f00142cf83a1003e52340f892772a0201d4233404980161d7c01d835d05820cfc14f8b730376185407082a5007e167c2b2948d255a100c61c403fa21e58bca4d91b88077161c8b880728063002c018812b16b203242c3917104bd00c6007868f0016001435781b916922d4430a81bb006213b427a8b4d0d2a1374465823f01124fba018c58d0c562104421880f10261c1c1c587ff019e152a00dc3d70d5e0ddc30b989b0a0a006c0d4401da42e0e848df401b801617d41ab9489080e007400d8c59189a163427a862b10764c744048c4e803f167c1d094c8803b08e4b83847908361d7200ac3d7157200541bb86173136522428281a900370cfc0dd835d001611a41ab85dd23da47a4ae484b90a7a38548f382f32c5100561eb8ab9002a2e8c19f835d03760e3c3c8878330822e6200ac3d70ebe2ae2007c065009601240278061002a003c00f830700360074018850d04ca06a40dd809103a20cfc0aa89111c2222ba018c01b0092013c0078307002a00c42c888ae8063007c00a81a9003a007c018852d0076141402640318036007c00a85911169007600f801d0092013c0078307129a070400a801f03520124027800f060e24ac13281d4803b0124027800f060e00744998049009e003c183801f0382262400a801f03520124027800f060e026a00ec031131e005400f81a9007e0072018d30910ba4c74018976d12b100c629c801d803e0054030806503521434026401b8092013c0078307003e018402f806300ca00c4057801b068a22bc46188c519da22da00dc01f015e007400d83451169007600f80af0092013c0078307068a22ba00dc031003e14144bb8015001e013c00e801b009202e446188b90bc60efc06982150bf205d47e781852195034e007804f009205f4264819e8173007c1a280af80620124027800f060e007c00a80af125611fc13281b0815f0124027800f060e02bc293852d125902be00f85050092013c0078307002a026e13281bb03a10136007804f0092012c23f81570c8900fe024804f001e0c1c00f81c1129a14b449940318092013c0078307003e25244978a79006214b437b803b8092013c0078307125e012c32288bd003e01344bb8159130245ac17f81fb20060ddc4704031802a22f401f801f84ca003c00a806100be013c00e801b0092012c0318065003e25dc6e3803102f606ac45e88c1117222dc456858d02ca113c0b9403180c2017c0318065003e) (ReplayFast.packedGroup 6 0x27cc98189da83a707bc20f848f016a033c1278a56816b289c0e982f903a602d4514841f06aa17d442241d3816a28a406785e5083e156c02189d90612074c1ad83730aae57bc0dc8821088e288a0e9c355317a194424791bd1c0a0d8c0e38f1f0aad02d62f28a2703a628ac05a86011c8a075e0bd8556816b289c0eb8595016a28820ebc0cf144e198c2f281d5af2a188205aca270bca074c51585870b1a45c451189d9016a0ac20e9c6630bfa19fc48a9379020236fc2ca886113b227c45108351047a1f020e8c41f0a45055e2938a1c819f107c56940a3853e14c45134039948e290401c8a4d02ae033a01cca4714821b5452481d300722774021851680731b540e982ab0c024c0c4fa835503725a3c5228a430c1e074497888132bfe146401c84150145074e5258a4d0cc6074c428877b0fbe07544fa955d05820d74342984d0b0e0c04a168a4483ab292c0e988510fbe198c3ab984d1486291440a869313ba1ba437d839483a7178cad6969713ba0cec1a089f5097a2054c548a432ef2155a051c37512e2028a0e8c8410d0a25ac516417b8d263c7c09141578aa2205452197dd06b61b54524844907e5033e4ee937910c2040452580cf074628b436f8a3e82034de44cd885c819f0404067851882031ab423c868b143628fc24a8a2c819f204c2fe95cb06ca28fc0ab80cf0b2a290a067c40b0201007e00f94f5019d007e067801f008635b2067c01f02f628da00fc3550386007c18480cf03a2589c60082071465033e0e1801f06aa1b542fa855d03a60a145d38649317a0dd406781c483a7070c00f81d18daa033c28e41c5847a5f1cbb1822103e5007e2fa83551562007c28e41c380865c8200fc41f003d05fe209848c82f7002c574400782f6001c6d5417b8a5610620a4c17b121d02c60588c70818303045a68b51169e2d640a48b5b1696149c341942a8293155c0608b4d16a2149c2528b5909ea1a0c0dd929b0baa2a1c3f98b5d263a053400a8b56818305245ae80c116b6155c5ab8a87002a2d3c5ac8b5113962d2a0a4c149169e2d2c44b8b5882932d645ab8b5102fe16340a4417f96a22d645ab84c13092161c0a4cb4f0a5605fc5a540c189822d645ab85e316a22d2c8a5814910a2212c3ef8b1f03862d7433f84e101824e4a0e1cb5916ae2d2c0a48ab90d6613ea0b9c00b06920cfc54a405b80b65c84184800b0df235540e3910280b705cc37c9511001621b402d81c70b4a4f2a0b9d737000a0d5411e896d0612070c03f97c302e5070eb9b8649317a00141ad867706aa08f420f85f5257a007cb11885f0ee6002c3508aa08257044c2d1859a80b71be4356847906fe0ab40e3911b00b604aa0d8c07f2d32280205bc619016d06b610492af047209a49668e2309d1069e002917103e25e3c1148266831f08fc20d8426828f013ca2f411d803a14146bd84ef13a504562f284812bde207c98e82ab0c02102c13d93ad0a2a08bc11984a709525dd2080c5e50bfa511c29584810f9a247c5a9954707524c943da814707e214040df851530ca4acc3eb40e58b6a144201fc03f21f6045487c40db8f8a36f42938d9e80bf052c9df401f82e6017c00f80cf819e002c57783090016078c0e381bb00125ccc1a48a98819f28f40f189db1472033c2ab860105564c0c4f985a706c65a3c30784471466208433b81d30b0e189c241847f1431033e51c89db0be61ab430b809b08f2522418589f31432007420385ff0a52033c152847f0bfe185c1ae80db0f6e116401c80ab06ee53c206dc6690fbe111cc268a34819f0d74b47838d14661e4c33b8770803f05cc02f801f147a00140f18a390d5a11a41ab80cf0aae036c5199171255a52340f896112e220ffc072936f0d261172067c61708f208e450c843d2e2217fc23f960f1466077c33285950ac5007e2f986ad031e11a41ab81e30df2010c00f86170472522421e9711082a105c70a960f00ea07a409080cf0d2a1a4c282859f1aca06b45d2811d25a9033e00286ad09ba04043f78ba5019d007e23486f9008600741ab80050d5a007c0d881a703e25844b88845d01c9069e0f181bb003a069c0e1833f06be58943c441c398ce318406dc5e10b2a036a0e0cd071041069e0d3801c836311a437c8043003a0d5c15282ab255a069e5c18b4b16fe03c619f8858803f1be40f183570d5a1a5434986e30a0a007c8b88d65035a571c0d382ab01e106b60dd9135221e0cfc30941a7838e571c00a8529234d067e23f975f0a524e0a0c7c5f324e6078c0048d7082e71b5437c951102e6007433f86d50df2078c2fe852b1252217c3b987df031e276c63185870b2a28cc33b92f52522077cc1289f2831f002c0dd933c82e71b5437c951102e505f600589f282e728e40058aea80bf05f442f87df031e05cc661835502e6330c02f8cbf19821be43ab92a71975063e0be885d0f06310c00e9841141105f665f805f26f233120b9ccbf00be33149bc885d0e0a178ca4c8a0880bf32fc561805f06ee0dd45af8c430ebe282202fcac3031e017c0f184f902fa1bec28291bf06c60d745af8c4322c205ca0c7cac32aa20c2402f81e309f205f437d850506ae28241088b650376310c19f910882fb2b0c6608cbf2bb62d7ca3581b91979017e0f18289197e2b0c660817d195a11fc247805e82fb32fcc4d8b5f0556180434a929306c6)) (q (ReplayFast.packedGroup 6 0xb0434589468123024407189d4812301fc4f380ab13d6277c04889d9019e33b44f640ab93be033c4f6867f012227648d7885f0fbe279cb9b86770eae278a048c9df019e27b4437887301de07bc295809113ba1a242528d5d0fe2038c4ea89db0a3e147427780ab0be615142a383e102fe06fc0de85570c160d9c0f58dc9288e247c42f8411081e1f4c3bd84d101ea05acbba87430e2207dc1618992815713bc344852b1b6a17043e785b72631024609180ab01de03944f2932f29fe02bc0b8851f01221472072c0cf13da07bc4ef852b01ca0eec08080f313a9039606789ed01e6033c4f689df03de14ac9b3885d263a217c3bd812901de21bc43980e519d2104c28e40e58d1614ac2ab83a303f60c1431e82c50586039449240ab83de033c4f689df0a5603ec4f2868726ce038c43189d50e0e04041dd84e309da151423b8307015602f42ab83a308de07ec423861f13cd04069b38861101e15e40a081f50aa6155a07dc3d1027a138a079c00300fd03be06789ed13ce038c4ea80ef13d617d4a52823d06aa1d444f1807f0c9204fc95e40ef81de198c03f40ef93ce033c48489ec81c7033c2d040d9a6f24bbc8ba40cf80fe015602a80d9019e277427a850501bb0c248ec40d9819e277429389de81af0b9c00840cf83de279c06789d913be01fc4e589da819f033c9fc807f0f62276a067c07f0c2a104c21589d501ee276a066c31126be088c13440c7942a028c53d40c58016110420c4047aa22011a056c00b0629028635881d881231ab438a40838aee02b2040c091027101e61a684aa80eb01d406c831700c5017e6168b048083192c32a84e4807b049c8e0403384e22c22008c03d240607bc008808323f500460f7803d24060044849803320b24824477853f2222481c07580811b1a0774169800b256246ea01ec05f0022424c0199059007a0ff41fb91f500f201044124079a3e647ec00890930e761e9cb61920880bf100401ec50f02b646ea019c03300be00cc0508079218e031406e8fff007a480c008909301ea48244778451118e0aa2050d54f0065020e29e920880f35ce4019405fa5ca47ea01ec03302a2577c03c96c68067444490481ef0a8214fc8fd92eb240500469048011222200cc901853f03dd00ce0a78011222248240f78541246e47ea008c011240600cc8fd92090a7a07ba019c0330022480c0758083218e481c02f81311e924164040814501e6078c05081190e5e00f4b3a8fb48143002ca82851e807b48240cd803d1ffd020e0758866806754cca0690c70022480c904819b1ffe585c82c9207006647ec0758081010639a40058437000a3982041d05901e6480c0a2808302321cac3a0816b0626033a040c299267500f604187250e865b2c294816c806714f41a240118296020401e801102624efa008c03d0802236433c90c701021364260814b241204cc0cd819d1ffe47bc0828fff23ea00cc00680cb00220f9490580d7237500ce11391ba80233ffc0198011237608ac113821d241602841e39162807b19e4863808109b247d4260920923f60f8401e819b02623ffc06696a51abe00cc39191f3072e4ebc7a495c120b23ed457897fc807b3c6401e8005039646ea040c14b026e529ca0690c701c63ed404080fb20b239a40779209033606744b88fff018e0402082d2090896114c40891f4820307bc28b852d0a4e1a32071c0e302960732067c16d03de149c28b403388a600ca05ac4190376048a049c5ff0cc6178c05180b5012607542c3859530fd024e2f180cf0b0e16342ca917114d22844349860f0bee024c4fd816703ad024e35780052fba024cbf040cf8bfe178c31088210fbe342a05ac5ff0cc6178c1c281d50cc6178c05a85572bde207c3829386816b05ec342858d13ca56b44288a350fbe25aa051c0cf016a028c082811f02022a0451e8155022a161c8b88110820317fc2f2932314ae198c33f8915020236fc2ca89df09ee27da08fca8314b217942ff8a7f0cfe14dc0d191af10c2204c42f877b08121ee422a83bb05d229bc310858d14ee18842c382ab0aae45c42c083652fd227aa082c0a303a2041208ac5e5065a532a082c105014629fc08280b5019e107c24781151462093c00e4115a996212c9a3829f2bd2295a082c0a3016a033c2f2810500aa16744e584fb14a5041651d8663081217fc2f2847b281628d442987b30f72204c21286210b0e15f41dd8457102e0792051c0b5020a028c0f7811f083e045428e9627146504560f789cb0a3a589c52840a38146041405a84090bfe033c20f848f03de045453686770bda108c3f387f714ae048c294814d282a151424d8a4909da1a5427291d3025e246a08ac1ef022a1ecc2f48a38822b07bc3f3855d0a9a226444a85e5024604b440e81c13136155c52b82130a5204520e0ca49282a295a096c5ff0bca107c0a986212bde0a9470785570c1e0ddc2fa957c814702d42ff80cf0bca04b454081ef014628e40e08a6d0bd21ebc3d987b5163e1fdc413934524ea0e1c0a941c1881217fc2118861243504b608292e703de02d40968a33099e29c2096c807046e28f41d3881c823f070411b4105820a1b243608005019e107c8f0924d2aa259b42494105825a1b1c067841f091e047c08281ee825b07bc0e9812d02c211a43a8841f091e033c920812309ea54e428b989b0aae) (q (ReplayFast.packedGroup 6 0x64213823b047e018c0e1951106ae001437c869529220e7426e82cb005258bca4d819d2aa65a24ae080b305e100a601485f500ea1ab400c8427047608fc03180052a221be41ce82cb03861a5426e846900e6019c78480e080cf01d400c9489038617d43568427047608fc03195110df21a54002839d09ba00a4039825106ae0b2c21f81ef08d25a2c54481ab025e019c04e82ef00d252bcaab409d800a1ab4233406788d22a24a44968b0bea1ab4213823f000a155c27e84670bea0d5c0d6846905de556c1d0955101725b6c07a850f0b4e04341d580ef00cd01cea8883570d5a171c13387ef05c100a62fa80750d5a00642139489000a544437c869506ae5abc124971308ce0bba00cc02900ea54441ab86f90c2a39443728019155a5c24b4581ed036606bc0a595c900e5006630a95c7035e5a2c06f80188053070c03a84692a220d5c00285f50d5a00a437c86151ca21a54307810b155a069c25f95b3076a027428e407580ea1a54b90407588d201d420b851c80eb1ab41ab846900ea105428e402b8056008c03a40d382b6064204dc3770c2e55f202dc3572b92571c0698ba502a20bc202bc05b0321014e01d8470802b04ac00a8180807b14a46bd403981aa015c01e808306ea0b4c0058039143a289404d80531435026ec4d82b10a66155a029c6a903de49b427a84a510764c7440485bb106100e602b80d503de00f41ba82d300160c2404d803924da20ec98e805300ae03540f782d3001600f41ba8309013600e493688430e0e26a452a409b83de626c1588557013614a452981b914a9026e2ab806d86c6470a01cc44b00ae035401e82d30016291c01c80a30aae026c28c4053abd2007a01ec1ef05a6035400580530a2e13d401e850501ba149c4fb4053807a0b4c06a800b13fe07bc02b866931360304155860100da27c402985ab05761a141b195fd265e16cc4bc406d801627dc4e589f2807b07bc07b82bd00ae0b4c06a800b020a1a0c936883b10721e0c3bb96990aae0ddc184835d00da4f4cbad91c7025207d4363803c820b0af4189805705a6035400586690a2e626c2ab835f2cc65a6407d8d1f0f0901b61ae830280af0b4c06a800b03de04ec33f866900da318c41c8b1f03d6155c0828127143e0c644b28056824f04ec33f806d18c6086c41c4105820a049ca8b406dae2e161c16980d5001607bc09d867f00da180c30586090aae04fc0a4831f00af02bc02b92f314a60cec15283650a5605520a4cab929fe0be209fc2d301aa002c0f7813b0cd2052409f851709ea580a09fc2d301aa002c09d83090c16155c1b886f9286901b616980d5001604ec036812b05a60354005813b00da54e42c3813f003e2ae42c689fe827f0b4c06a800b027619fca7f8a1f0dae217c3ef896b003e0b4c0be80d482770b4c06a800b0709035609182d3061202d40e383492ea500d601a80d513ee002c55940d581aa1b541aa813b027e002c528815714a904fe06a86d502460d541a486f9002104ee14f8a57001606ec1a4813f054e443206ac0d50016296c1ba82b114a2295c529858b10ea15b42ab40d58612048c05a81c706925ccc93d4035806a2c0c0058a50806b03541ae803481ab295c0058b06806b059c13f8673027619fc0c380b5006a002c44280d482cf059c0f7800b14aa4c0c2ca855731360ddc2828a3f09ea46fcbae921682cf0cf40e38419016a2c140bc800881ab055c06a415b8146284a0abc3650eb105569cb86da81db31fc07b801c819757a406540cd80b62cb40668b2f106e048a066c29f055e016e0e380b500b6033403f835702b5033602d8abd024602d407482b280b702d40e38123053e016c566848106aa070c03f83490022441c06686f901da2dac9a495b0819b02d40e3801121da1be415593491521016e09181c7016a016c0ab8a91019a0aac878815521da056c1a4804300fd03360ab8a91016a0a94066835706aa01fc4158abc819b055ca8f812300b602d40e38b070be60a7c0ad83df047a010c56d95b3019a11fc29491d282b7048c55e817701d2160a0abc12300b602d458386ad053e026c23c8abd033e2b6a0aac29f0d8e44fc00482a68033185ca70801882a71ae435d862f0c6216cc0b48322829f0d0433186ab0b5e4a8cb4b4119962e0ce2077c5430a82187c92c406980d2062408c818b030a42a429e90ac807703bc0a792c10075053e07781079582185c2eb40ef8ba6111409c86c7029e0cd49688331059e00fc0ba80ef010e041a0a7c139028b1b9437c4141ad723a1209fc1c7001604fca9681991e9d04fe0e388d307b2071a09ecc910fe904de0b283b8826716543329393057e222c41d82b903be1f1cc1d82f68263005c21b8188825b28340518a54824f14ac202411f8a5a055a08cc4770766150429e9032822b147c22081ee817345c405c948c81af0d6406b410586ca16f2073c5f5174e0d54a5281c48197178c20685ff0a521a8c23f81532eda116422a85450a92085c06583e501cd040640a80ac81ff002c04840fb83ba1a6c6c640f59c1e594c0c840a1955a03cc1ba81c7047a028455680f30dc60dd473383890866570c187894302721062050caad0dce028437d40f3afae49ba077d2bf284a03fc199403b80764454243911881cb039468985271a11039629685291af1038e326876e819f06bc09140ab86d6) (ReplayFast.packedGroup 6 0x541ab83550016071c05a817703de005c00d802b801603a401c84f51535006e17e85d8802f002c00b80351539005e00580170a4e2bec01c8a9a802f14148994015802600540e3800b2e42004c00a81c700165444b1795c9036a003c28281ef0032010c2d4801700360644015802d067e02c46328c710a8e256c33387f5030a0232016c02d016247fa016c165218606641ae91e88057071c005804301d9006e005802b003a006c19f8c8118d631ec341849d0b2a3d14099401b8036112c23f80bb23ed00ae0da802b033e006a015c01b2802122462d4017802600540e3800b00865444ae481b503de00640078181002e00ac00d844b08fe02ec08e8489033e31ca00bc4f52a721f7410180f11a6d00560f780190026003c00a801709ea54e43ee801f18b634dc0b2833f0d02060200bc1ef002606ec00785052212005401c80172a2207bc009833f005a44cc0e1857b0162006c296852918d500b600785052212004c19f80150072005c0f78469001e44cc487804302ee1db40928413014a3c244b48052802b003c2828013002a00b403f800b069202d4884402d83865c84a888469002a003c28281ef002606440168177003611fc01e913323fe490c0c684371f8100b60c8951108d20054007850503de004c09280a51e12029c0348f2500ae006c22580c2802b004c016800b005607bc00781bb221a00f400a9720807b14b401e402d801e18d2015c1ef06920cfc03f802b09de007c633402b83de003c6bd8c7300860b1c0158da28033004c007802d003201fc0058349038e02d402385050c6a4422023c02d0026002c05a81c700320a7c007835502ee03a428290ab21521b1c2ec4019805a00e400bc0ff016a071c00781350831004e00780130072024409581ef0d5a5c840e185170d06005c00c802d008e286451b8a3308f2130c3d5888b0aae210440982d6808f003c28b84a50d521a0c01c809106ae07bc6f4813301ee27fa016d72108d20d5c00285f50d5a52348b881f12e224ab41d782292f1e08e411f951f0d26119c0644019993e007200bc039012200140f7800f0bea005c00e8a5509ce26a409e8a50802f14b4341863f29564e5413a8a370fca29cc30781428027295c0098a27001e07bc51c812b00b20642009c01315020f7c50086ad08f2155c1af861501a2104c0078a4903de295c29384a5032228e409582ab0be211dcaea822d0d220eec3b487d11b69004e0078a4903de295c29386ad0daa004c51384790aae322442e8783002e5c840d840178daa5cdc324802a8027003c52b8c551491003e00c800f001603fc0f78039002e00b40098a1f1502295c5008a27067a18dcaf48a388027003c00c80170026192432e86ad05a200b407f8039001607bc15c8a8114ae29d4295854f26ce1a1c42f880b147100b60078017003203fc01c80130572002cc4d855701fe28040c8833d11e9005e00c800f01fe00e400581ef002e626c04183750aae289c52b83090a5201b200bc0130c925cda007c1230026197432886490bea005c0bb93172e9a042419784f1047a003c043826d005a4d2426387bf097e0f54535402d8026192400b973702ed005e0e3801900261924328865d0092011c00b95030bea1ab4031823d059e0b3419a8a6b028a10a4044839f0059018e00c8047038e02d402b81730072429402fca9502ca2a72023c01900261924328865d0092071c0238e650026006432486510cba0124023806303de17d4365835500ca002402f4065a7f207bc0e38a890fc1018e1aa81c706fa060a024c6ad00dd011e37c86c706aa0cec00c80b5038e004c32e86510c921ab40f7806f0fde094c023806302c244b4040804908c201aa023c6c7008d018e02f90aa808f02d40e380728027006403181ef0d2a019400581c7016a021402380130d8e0d540bb87ef1c8225a412d82532f72019c039d0ab01d200e43d88a9880cf1a5435686c107f212b4363833b00ce020402483b10c2a079c1bd82ab0c2e2a2a033c6ad000206dc4c5837a8027011c03180190d2a0194042800b038e019ca578aa51df2004c2fa81772e9a4d2411e926f056e0184b2b826880cf011c03180190d2a0194042800b038e07bc2fa86ad00ea11dc0398615031e022c033851d1c75022eba6817502060a0203ac1c70bea00ec22280690dde1afc0bb974d00c101ce0e386ad08ee123c0338177269208f493795b30dca01240504067826238ea023c06500c6006400581c70d2a07bc9b1941300ce1b3c039813910522a24ad9804680e752bc5528ef9056e0e22033c0650032018ca74869526c6021400581c703de0d54a4980671ad6000402f87e080cf03147328a89027101960918019012200e4031989b0aae06449818a0106aa0562031c0630032024401c8a57150207bc1b286df1471018e00c800b0032013605a81c706121be4881402b86aa49bc00f85cf005308f40d24019ae42019c00c835708d200142fa86ad00861a541ce8177005612bc256802900c6147425d8065012e013425b40678032194416582c9058e5c8420c806700e61bbc0e38107074a0ee405a8529223101ce00c82cb05920b1cb90806702ee071c1ab84690bea1ab41bc92c10dd639440548121073e0b8c170841d0116005a033c7bf028e0de2014c35708d21ab432784af095a00ac01680a50a39006635685f500ea)))) (q (q (ReplayFast.packedGroup 6 0x92026c0710062095402640618102015c9304037806e0d3419d806100c6020403681c7016a0a1c89f406dafba5f840cc8081058e05040584063858e0564091406186960d340484037869a001200ad2df02a50016002806300de03dc030400583de01b4002807b00c602041a085e301b20f6c44f88a3006e214c425885512161ee440993470e0e0054515847f00fd00562ab8239024611e430c80bd1ea638cc0f284f31c41001603d8063010202cc2f1834100463d4c06c8037142e242c0518643127e155c0918517000a005203dc12300f6018c1a083db109621549a387070126242c2ab409381521abc30b989b0886145c2038809143a26a452b407b8daa018c1a0802307b6214c42588550f72204c9a3870700f602a400b80a3025a2b4c43d887d00ff024c065407b838e02d4064406d80c6017e0c885b100bd019e0e380b52215018e0f789ff00c6019c0368a0480c728044f88067140a018c4ff809703262ae2033ca010cfe018c331806713fd01b6054812280cf03144fb406594920a7c57d806500ce0f5c57d40679af601b403d8c7280cb01b46d1806518e60d1c0554065801601b4032885d0e0a51cc40a8d9080cb0b1c6d1806d266e2e44bc4815d1af61a2c1b287f880bf0bb4342866306820d7416094f3029e1de43c8830306020e3c1c680f9055206fc107873d129e073a02dd31d0e0a0a32025c6950226016c352804b0d261a5403284f500be019c1ba8083023e5f741848091023647645298a1d1c1a2722033c12300bf012c032805f00b6164cadb406580be016c025867d00ca0f5c1a6951b019a01fc15d897f160d0196032805f00b6012c0118a5707be289c2e1819080cb017c02d806514ae1a4c53a804b0d2a149c9de8a1307be17dc14d923b144d019602d83d703760d340e380cd0131017e02d86630cde01fcbee83510dc60dd404f812280b7012c349806500b201bc02f84f50246020c033860500b5019600c83d70012007a025c04b0d2a044a025c6950096019435a807480cb1a5402580a500160192052c69500ea012e34986950c82029449180d10696034c0918afb15ee012ca8d8de50bee21443b88af481a71a5405280d1069608f432883750106002c51f833914362924a90815d081a14a4a4e40d181fe2a6a052c6930d2a19441a898a904120344bee81590dc6029452280b5038e0f3a068c34d0199033e00c8010819b5f741a886e30021031629584b2806f296c00c8b0b001600dc1a680c48193006489e40c78bb65f72062c01106a23212061c37b083102fe0728dab0962361205cd09f03de04bc92b844124c214f4b86924c816f0b0401c400f801e0402059c00f01ad02c600781148067003c01940ad801e031a025c00f009502a600780be814f003c28440a5801e159a050c00f015902760078db28137003c112405d801e017204bc00f09f5023600794b08117003c0af4089801e5faa043c00f2f39021600793ea8103003c37b4075801e2bf2039c00f15b901c60078a9280df003c53f406d801e3682035c00f165901a60078dd480cf003c52c4065801e292a031c00f140501860078a3a80bf003c53b405b801e28a202cc00f14f5015e007851e80ab003c5844053801e2bb2028c00f1661013e0078abe809b003c5914049801e2f02023c00f1789010e0078d9c807f003c695403d801e2ef201dc00f1bf500e60078ca4806f003c6e14035801e36ea018c00f155100b60078ace8057003c58d4029801e2eca013c00f06b1008e0078520803f003c594401b819a064200cc00f0df5005e50380a31449005600780370dee003cb4f849907ea138c6818521063a3c9452e844103c500160028619015e02f403882b501d6213c05b92f31742076c10284630046009c1e24013806e003e00785f5002600540f78019038e57249be801b002e295c51f8a0d0072015427a835700b60c7452a809b0902155c1559194802f0054009801f002e024200fc019036a00540f78013001e00e452482411425006e00c81b5002a07bc0078449003600a4b9080910072292454084a5282a175499285a3003e091c48f4029802a00ac52b401b802a004c0158a12803300540f78013001e00a400c8043012200e40c880d31492295c509826b010602d200cc0290036057400a81ef0026003c28b802d14ae280429380310fd64dfc00c8091067a1282016c015002600e400b80548053005400d815d005200ae01c9721012100a600a800f1492295c54083650341006e00a81ef0026003c00d80290a2e00ac19d8357012200e452b8a1314021294a0a828f0fd62a049bf96990aae00b4069402b802600a4015402d86ee02f4067402b802a07bc009800f0bea1474282846908b61b4c048833d00a100a628e8ba68037048c00ac00f0352005400cc013002f147423440158026003c2fa86ad0016071c05a8015002e05dc00c890f003605cc89b80812212123c3638615031e5614125401b801e141200cc00b02ee02d40e390ad01d200e402f40178016004c28e80e6802b002c0e380130bea13b400a823d06aa15d4bb1801702ba00a419a82cf06120514214804f091e00fa00bc013001600542ba80e70d7e13b400b804d06aa5d8c2ba81c70bea01840798615091e00ea00bc0b5038e0c248514015801602d40e3800f02ee00ac00d81732149004e00780130032) (q (ReplayFast.packedGroup 5 0x1e00f8cdf00be007c01b8007003e337c3368011157631fc00986b918ae128c4254011800e00440ae802106ea012c01782c7023100be005801f19be19b435c884b268e004c52a849f029a2892010c007160a007c66f849f0c52212c9a3814d00da215c38481232c9e31f457c87bf06b60e3a003c01102ba007c33686b910964d1c58f802f0042337c0308007006a5f8402240358a5601f2010cb1f19be00d400380db30de0084295803a807302bc8924035963e00d4c37800b193629f2017ccdf003e19b455d8c7f194e127c0a689bd0a56018c62b8c71015e00ba01ac21b165500be0608c89194d004600f8cdf0cda00440178b050d72212c58f80351b7a00e43e2803b8a62344c0579449039100e664d8dbc806b007c66f8b050026626c6bc80e5007100be008801f19be00bc55d862910964d1cb2194ed15f25cf4003402f803e00bc24f8cdf0cda00d435886b910964d1ca76814d0a560a7467884791a5900d600f8cdf0cda1ae442593472c8653b4638852b3136329a008c01f19be19b401a849f00ae00f401d849f003e337c33686b910964d1ca76814d0a5600fc040801106a2008201fc01f0cda1a94009837516e20ac4693880506c62fcc1a891ea807b007c01a802f15762b2c314884b268e53b406183df000d00ee35c884b268e53b40a6852b18ae004c653403598fe00d45cd4039a8f206ec52a4035803e19b435c884b163e00d499b8dbc806b01345824033806e007e0348051006a01640dd803d007602040b18039003e002c64d836510c600cc383854908ee031c2e4403d807a01641eb801e807b01640348035008600e400f8013313600fc01e858f2ebd014601a8051007e14a4034405180a2023401d40518026007a021c051003e010c01d83d700b1010e028801f00861b5401a853500d2020402c800b0376031c89f405180a200ec021803906d602dc01a825900b1014600f8013007e00e40218005069e00d2027c6d5006e003a026c04b06ea022a003c007165500ce295808e801f003c028402d806e0042007c06f011200b4409801f00e21804035800f2bea00aa007c019001e51ac02e400f803e01bc038802d10265f042d9806b0112048c0198815001e021c026810f006100ce037801f00e2013c04d86bc805b106401687870066048a016c01f00aa1204016847f07be01b2019c04f00de00cc038405580e61e5403780550a4e14a403a806d0f7e0d6c0428089072501ce3fb8072806700cc1b44073810a1522037c29d014d01b6039803700da015c033406d874a0d44091807315b22b44c2a88510ee61a8454b4063806e14ac02d811710ba261a012c03700b6) (ReplayFast.packedGroup 4 0x55743ab858730ad007600780370ec5005600a800e8037003c00d835d05820c6c18981370245006e007866d0cc62baa007c007003600ac007815700d5006e05388150062048c00d87730d42014a00dc00f06ca217c9828006802f009c016401380ee0d440098077002e001c40a802902ae012200bc5570022011c005801586a2004e00c802c80230074010801101060dd4009833b0036185cc30801480230074011801706b60dcc00f80110daa001c00780b52b5e0d445424021802e0ca41ba801d0046007e0278066803b0a741ef801b8022155c00d81ef002200741eb8a8c803b001c01b81bb003a0134036401d8bc611fc294884c803700442ab86d507ae003a00bc04b011500560038083001652440f7812d015a005c04e80a3090a1462009c04b00262c5c9684013819e028414e85570023006400880070daa003c00d804f0cc61a9c5e14011809642f2003c021003a001c0f18007003e00440098cfd004a319400a8a36803b00740108011000e007c0f18d6d0a5600cc12e805b19fa217499b936700722e0200ac40d0a520d1c0b280152e59007600e8021800e2ba200ec021003a00961eb8007146d0086008801d002602fc00f8007000a0d34632807902ca18bc00a8512803b00741a2801101b6007c1b28024803b001c6b64011803a))) (q (ReplayFast.packedGroup 3 0x35fa00ac0650a5e24f2009c0012b7e000455b81ef0df205ba008c1c70001003e26480652a7203ea000c057002a006400780110a0a00042aa80fd001a608a007c1ef00260584007401583de004e00c84408023004400c8e5e8023004c00c81ef197200442204013803238fa008c001261d00160068004801f00642ac400983de0064004400d801e003402683090102015c8f0400d80320d44003800d06a208f496897e1001e0dc42bf400d847a4b44006801106e2003a008c01107020aac009400f800e00540078011003a2cbc0888aee801f00640078017002b006c00a8abd0036005400780070bc6198ca6688510fbe) (q (ReplayFast.packedGroup 2 0x4c00097410022000c0068197032a498484f9257131a132422592e51add0036ba08199032a5c2c0719261213e495c00790748007004c00886f9000200340f780172cea259c93090dd00325d042bd80150006495a00cc4c125ca025452e907501f602e200bc0130df2000497280571cf5000e0b284f50006) (ReplayFast.packedGroup 1 0x2800700120034008800100060654009800b25ca0c7455b95c9012a02ecaa984e30082104c57382f508c2098a006c0570df2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35716 : (runProg 6 (evenMask 217) (s35716,get4 s35716 0) p35716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h64 h78 h86 h91 h96 h106 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R Z7005 u46 46),(R u1 Z4 1)⟩,⟨(R Z964 u91 91),(R (R Z4823 u78 78) u124 124),Z7761,(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5376 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),Z5958,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4012 u78 78) u106 106),(R Z7199 u111 111),(R u1 Z180 1)⟩,⟨Z1151,(R (R Z4902 u78 78) u124 124),Z1151,Z1151⟩,⟨Z2044,(R (R Z5563 u109 109) u124 124),Z2044,Z2044⟩,⟨(R u57 Z3001 57),Z6266,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4302 u124 124),(R Z7442 u28 28),(R u65 Z422 65)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R (R Z5029 u15 15) u109 109) u112 112),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2266,(R Z5717 u109 109),Z2266,Z2266⟩,⟨Z3323,(R Z6526 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z655,(R Z4696 u120 120),(R (R Z7640 u28 28) u111 111),Z655⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5273 u106 106) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2662,(R Z5796 u112 112),Z2662,Z2662⟩,⟨Z3589,Z6769,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,Z7053,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4853 u78 78),(R Z7802 u64 64),(R u68 Z1008 68)⟩,⟨Z1937,(R Z5396 u109 109),Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R Z6028 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4046 u78 78),(R Z7292 u64 64),(R Z251 u22 22)⟩,⟨Z1180,(R Z4946 u15 15),Z1180,Z1180⟩,⟨(R u57 Z2091 57),Z5580,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6334 u46 46),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4418,Z7468,(R (R Z488 u78 78) u106 106)⟩,⟨Z1471,(R (R Z5048 u15 15) u124 124),Z1471,Z1471⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5736 u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨Z742,(R (R Z4739 u15 15) u78 78),(R Z7681 u64 64),Z742⟩,⟨(R u65 Z1700 65),(R Z5292 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z5814 u124 124),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3639,(R Z6829 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,(R Z7117 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4869 u78 78) u112 112),(R Z7833 u46 46),(R u117 Z1062 117)⟩,⟨Z1972,Z5417,Z1972,Z1972⟩,⟨(R u121 Z2930 121),(R Z6126 u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z329,(R (R Z4112 u15 15) u124 124),Z7356,Z329⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4978 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2189,(R (R Z5669 u106 106) u124 124),Z2189,Z2189⟩,⟨Z3197,Z6410,Z3197,Z3197⟩⟩,⟨⟨(R u4 Z555 4),(R Z4585 u106 106),(R Z7488 u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1504 32),(R Z5204 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2463,(R (R (R Z5761 u106 106) u109 109) u112 112),Z2463,Z2463⟩,⟨Z3441,(R Z6678 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4774 u78 78) u106 106),(R (R Z7701 u28 28) u46 46),(R Z780 u15 15)⟩,⟨Z1787,(R Z5310 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R (R Z5836 u109 109) u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,(R Z6875 u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R Z7155 u111 111),(R u68 Z161 68)⟩,⟨(R u86 Z1119 86),(R (R (R Z4885 u78 78) u112 112) u120 120),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u86 Z1119 86)⟩,⟨Z2009,(R Z5545 u106 106),Z2009,Z2009⟩,⟨Z2946,(R Z6190 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),(R Z4240 u120 120),(R Z7397 u64 64),(R u68 Z367 68)⟩,⟨Z1319,(R (R Z5012 u15 15) u106 106),Z1319,Z1319⟩,⟨(R Z2236 u111 111),(R Z5691 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3242,Z6486,Z3242,Z3242⟩⟩,⟨⟨Z606,(R Z4647 u109 109),Z7592,Z606⟩,⟨(R u32 Z1557 32),Z5249,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,(R Z5778 u106 106),Z2581,Z2581⟩,⟨Z3501,Z6725,Z3501,Z3501⟩⟩,⟨⟨Z879,(R (R Z4792 u78 78) u112 112),(R (R (R Z7729 u28 28) u46 46) u64 64),Z879⟩,⟨(R u4 Z1825 4),(R Z5359 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R Z5858 u120 120),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3733,(R Z6943 u111 111),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,Z7017,(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R (R Z4839 u78 78) u106 106),(R (R Z7767 u64 64) u111 111),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5381 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z5974,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4021 u78 78) u112 112),(R Z7237 u64 64),(R u65 Z207 65)⟩,⟨Z1158,(R Z4926 u15 15),Z1158,Z1158⟩,⟨Z2056,(R Z5567 u112 112),Z2056,Z2056⟩,⟨(R u57 Z3011 57),(R Z6282 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4309,Z7448,(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5034 u15 15) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5721 u120 120),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3339,Z6538,Z3339,Z3339⟩⟩,⟨⟨Z663,(R (R Z4711 u120 120) u124 124),(R Z7656 u46 46),Z663⟩,⟨(R u32 Z1620 32),(R Z5277 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2667,(R Z5800 u112 112),Z2667,Z2667⟩,⟨Z3595,Z6781,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R Z7064 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z4857 u78 78),(R (R Z7814 u46 46) u64 64),(R u68 Z1015 68)⟩,⟨Z1954,(R (R Z5400 u112 112) u124 124),Z1954,Z1954⟩,⟨(R Z2885 u64 64),Z6054,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4060 u15 15),Z7302,(R Z276 u78 78)⟩,⟨(R u32 Z1190 32),(R Z4950 u15 15),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2102 57),(R Z5585 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6350,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z493,Z4506,(R Z7475 u46 46),Z493⟩,⟨Z1476,(R (R Z5052 u15 15) u120 120),Z1476,Z1476⟩,⟨Z2403,(R (R Z5747 u120 120) u124 124),Z2403,Z2403⟩,⟨Z3390,Z6630,Z3390,Z3390⟩⟩,⟨⟨Z752,(R (R (R Z4743 u15 15) u78 78) u109 109),(R (R Z7686 u64 64) u111 111),Z752⟩,⟨Z1729,(R Z5296 u112 112),Z1729,Z1729⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z5818 u109 109) u112 112),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3647,(R Z6837 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R Z7122 u28 28),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1103 86),(R (R Z4873 u78 78) u124 124),(R (R Z7837 u46 46) u111 111),(R u86 Z1103 86)⟩,⟨Z1976,Z5531,Z1976,Z1976⟩,⟨(R u121 Z2934 121),Z6142,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4190,(R Z7369 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R Z4997 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z5673 u112 112),Z2196,Z2196⟩,⟨Z3203,Z6430,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z574 68),(R Z4608 u120 120),(R Z7556 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1512 32),Z5224,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z5765 u106 106) u109 109) u124 124),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,(R Z6686 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4778 u78 78),(R (R Z7708 u28 28) u46 46),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1796,Z5329,Z1796,Z1796⟩,⟨(R u117 Z2739 117),(R Z5841 u112 112),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3710,(R (R Z6882 u64 64) u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3976 u15 15) u78 78),Z7161,(R u68 Z165 68)⟩,⟨(R u86 Z1124 86),(R Z4889 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2022,(R Z5550 u106 106),Z2022,Z2022⟩,⟨(R u57 Z2950 57),Z6214,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4265,(R Z7422 u64 64),(R u68 Z377 68)⟩,⟨Z1327,(R (R (R Z5017 u15 15) u106 106) u120 120),Z1327,Z1327⟩,⟨(R Z2240 u111 111),(R Z5698 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3259,(R Z6494 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z619,(R (R Z4659 u112 112) u120 120),(R Z7604 u64 64),Z619⟩,⟨(R u27 Z1564 27),(R Z5258 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2608,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2608,Z2608⟩,⟨Z3539,Z6733,Z3539,Z3539⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4796 u78 78) u124 124),Z7736,(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),(R Z5363 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z5862,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3739,Z6964,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3792,(R Z7028 u111 111),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z4843 u78 78),Z7782,(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),(R Z5387 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2844 117),Z5990,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4034 u78 78) u120 120),Z7252,(R u65 Z214 65)⟩,⟨Z1164,(R (R Z4934 u15 15) u124 124),Z1164,Z1164⟩,⟨(R Z2078 u112 112),(R Z5571 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6302,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z453,Z4380,(R Z7452 u64 64),Z453⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5040 u15 15) u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2316 u46 46),(R (R Z5725 u109 109) u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3353,(R Z6554 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z675 u46 46),(R Z4722 u124 124),Z7671,(R Z675 u46 46)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5282 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2673,(R Z5804 u124 124),Z2673,Z2673⟩,⟨Z3615,Z6788,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3839,Z7076,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4861 u78 78) u106 106) u112 112),(R Z7820 u111 111),(R u53 Z1038 53)⟩,⟨Z1961,Z5407,Z1961,Z1961⟩,⟨(R u57 Z2918 57),Z6094,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4082 u15 15) u106 106),(R Z7306 u64 64),(R Z303 u15 15)⟩,⟨(R Z1205 u22 22),(R (R Z4969 u15 15) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5661,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6374,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z532,(R Z4542 u124 124),(R Z7479 u46 46),Z532⟩,⟨Z1495,(R Z5056 u15 15),Z1495,Z1495⟩,⟨Z2409,Z5752,Z2409,Z2409⟩,⟨Z3417,Z6646,Z3417,Z3417⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4747 u15 15) u78 78) u120 120),(R Z7691 u28 28),(R Z756 u111 111)⟩,⟨(R Z1760 u106 106),(R Z5300 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2724 53),(R (R Z5822 u109 109) u112 112),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3674,(R Z6844 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3876,Z7128,(R u4 Z144 4)⟩,⟨(R u86 Z1108 86),(R (R Z4877 u78 78) u109 109),(R Z7842 u64 64),(R u86 Z1108 86)⟩,⟨Z1986,(R Z5535 u112 112),Z1986,Z1986⟩,⟨(R u121 Z2938 121),(R Z6158 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4214 u106 106),(R Z7385 u111 111),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R (R Z5002 u15 15) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2212,Z5679,Z2212,Z2212⟩,⟨Z3208,(R Z6450 u28 28),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4623 u109 109) u112 112),Z7568,(R u68 Z583 68)⟩,⟨(R u86 Z1531 86),(R Z5228 u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5769 u106 106) u112 112),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3475,(R (R Z6698 u46 46) u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),(R Z4782 u78 78),(R (R Z7719 u28 28) u46 46),(R u1 Z814 1)⟩,⟨Z1808,(R Z5333 u112 112),Z1808,Z1808⟩,⟨(R u117 Z2744 117),(R Z5845 u112 112),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,(R Z6900 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3986 u78 78),(R (R Z7167 u46 46) u111 111),(R u68 Z169 68)⟩,⟨(R u86 Z1128 86),(R Z4893 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2027 u111 111),(R Z5555 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2954 57),(R Z6230 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4272,(R Z7430 u46 46),(R u1 Z389 1)⟩,⟨Z1336,(R (R Z5021 u15 15) u109 109),Z1336,Z1336⟩,⟨Z2245,(R Z5704 u120 120),Z2245,Z2245⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z6506 u28 28),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z639,Z4674,(R Z7626 u64 64),Z639⟩,⟨Z1593,(R Z5264 u120 120),Z1593,Z1593⟩,⟨Z2613,(R (R Z5787 u106 106) u124 124),Z2613,Z2613⟩,⟨Z3564,Z6742,Z3564,Z3564⟩⟩,⟨⟨(R u86 Z908 86),(R Z4815 u78 78),(R Z7744 u46 46),(R u86 Z908 86)⟩,⟨(R u4 Z1838 4),Z5368,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z5866 u124 124),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3758,Z6972,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R Z7036 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z4849 u78 78) u106 106),(R (R Z7793 u46 46) u64 64),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),(R Z5392 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),Z6010,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z228,(R (R Z4039 u78 78) u124 124),(R Z7280 u111 111),Z228⟩,⟨Z1176,(R (R Z4942 u15 15) u106 106),Z1176,Z1176⟩,⟨(R (R Z2082 u112 112) u120 120),Z5575,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3060,Z6318,Z3060,Z3060⟩⟩,⟨⟨Z462,Z4398,(R Z7458 u111 111),Z462⟩,⟨Z1455,(R (R Z5044 u15 15) u124 124),Z1455,Z1455⟩,⟨Z2321,(R Z5731 u109 109),Z2321,Z2321⟩,⟨Z3372,(R Z6568 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z734,Z4731,(R Z7675 u111 111),Z734⟩,⟨(R u1 Z1663 1),(R Z5287 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z5810,Z2680,Z2680⟩,⟨Z3620,(R Z6792 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,Z7080,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z7826 u64 64),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1966,(R (R Z5412 u120 120) u124 124),Z1966,Z1966⟩,⟨(R u57 Z2926 57),Z6110,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z321,(R Z4104 u15 15),(R Z7343 u28 28),Z321⟩,⟨Z1235,(R Z4974 u15 15),Z1235,Z1235⟩,⟨Z2151,(R (R Z5665 u106 106) u112 112),Z2151,Z2151⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6390 u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4566 u106 106),(R (R Z7483 u46 46) u111 111),(R Z544 u91 91)⟩,⟨Z1499,(R Z5198 u106 106),Z1499,Z1499⟩,⟨Z2418,(R Z5756 u106 106),Z2418,Z2418⟩,⟨Z3425,(R Z6662 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u32 Z772 32),(R Z4768 u78 78),(R Z7695 u28 28),(R u32 Z772 32)⟩,⟨(R Z1764 u106 106),(R Z5304 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2729 53),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R Z6868 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R Z7136 u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z1115 86),(R (R Z4881 u78 78) u109 109),(R Z7846 u111 111),(R u86 Z1115 86)⟩,⟨Z2001,(R Z5539 u124 124),Z2001,Z2001⟩,⟨(R u121 Z2942 121),Z6174,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R (R Z7392 u46 46) u111 111),(R u4 Z353 4)⟩,⟨(R Z1310 u28 28),(R (R Z5008 u15 15) u120 120),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2224,(R Z5687 u112 112),Z2224,Z2224⟩,⟨(R Z3233 u64 64),Z6470,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4636 u109 109) u120 120),(R Z7579 u28 28),(R u68 Z590 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5232 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5773 u106 106) u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,(R Z6710 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z845 65),(R Z4788 u78 78),(R (R Z7724 u28 28) u111 111),(R u65 Z845 65)⟩,⟨Z1816,Z5339,Z1816,Z1816⟩,⟨(R u117 Z2749 117),(R (R Z5851 u112 112) u124 124),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3727,(R Z6928 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3996 u78 78),(R Z7172 u64 64),(R u68 Z173 68)⟩,⟨Z1135,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1135,Z1135⟩,⟨Z2032,(R (R Z5559 u109 109) u112 112),Z2032,Z2032⟩,⟨(R u121 Z2979 121),Z6246,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4288 u112 112),(R Z7438 u28 28),(R u1 Z402 1)⟩,⟨Z1340,(R (R Z5025 u15 15) u120 120),Z1340,Z1340⟩,⟨Z2254,(R (R Z5709 u106 106) u109 109),Z2254,Z2254⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z6517 u28 28) u46 46),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4686,(R Z7633 u28 28),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5268 u106 106),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2639,(R (R Z5792 u109 109) u120 120),Z2639,Z2639⟩,⟨Z3574,Z6749,Z3574,Z3574⟩⟩,⟨⟨(R u27 Z928 27),(R (R Z4819 u78 78) u112 112),(R Z7756 u111 111),(R u27 Z928 27)⟩,⟨(R u68 Z1854 68),Z5372,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,(R (R Z5870 u120 120) u124 124),Z2806,Z2806⟩,⟨Z3762,(R Z6982 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R Z7006 u111 111),(R u1 Z6 1)⟩,⟨Z966,(R Z4824 u78 78),(R Z7762 u64 64),Z966⟩,⟨(R u68 Z1863 68),(R Z5377 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z5962,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4018 u78 78) u109 109),(R Z7201 u64 64),(R u1 Z186 1)⟩,⟨Z1153,(R Z4903 u78 78),Z1153,Z1153⟩,⟨Z2050,(R Z5564 u109 109),Z2050,Z2050⟩,⟨(R u57 Z3002 57),Z6270,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4305,(R (R Z7443 u28 28) u64 64),(R u65 Z424 65)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5030 u15 15) u109 109),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2267,(R Z5718 u112 112),Z2267,Z2267⟩,⟨Z3327,(R (R Z6529 u28 28) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z657,Z4702,(R Z7641 u28 28),Z657⟩,⟨(R u32 Z1608 32),(R (R Z5274 u106 106) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2663,(R Z5797 u112 112),Z2663,Z2663⟩,⟨Z3591,Z6774,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7057 u28 28),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4854 u78 78),Z7806,(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),(R Z5397 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2881 u64 64),Z6034,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4047 u78 78),(R Z7296 u28 28),(R Z254 u22 22)⟩,⟨Z1181,(R Z4947 u15 15),Z1181,Z1181⟩,⟨(R u57 Z2093 57),(R (R Z5581 u120 120) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6338 u111 111),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4490,(R Z7471 u111 111),(R Z490 u106 106)⟩,⟨Z1472,(R Z5049 u15 15),Z1472,Z1472⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5737 u112 112),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3384,(R Z6614 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z743,(R (R Z4740 u15 15) u78 78),(R (R Z7682 u46 46) u111 111),Z743⟩,⟨(R u65 Z1703 65),(R Z5293 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2715 u120 120),(R Z5815 u124 124),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3642,(R Z6830 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3863,(R Z7118 u28 28),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4870 u78 78),(R Z7834 u111 111),(R u117 Z1064 117)⟩,⟨Z1973,(R Z5522 u106 106),Z1973,Z1973⟩,⟨(R u121 Z2931 121),Z6129,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z330,(R Z4116 u15 15),Z7357,Z330⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4992 u15 15) u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2193,(R Z5670 u106 106),Z2193,Z2193⟩,⟨Z3198,Z6418,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z557 4),(R Z4586 u106 106),(R Z7511 u64 64),(R u4 Z557 4)⟩,⟨Z1506,Z5206,Z1506,Z1506⟩,⟨Z2472,(R (R Z5762 u106 106) u109 109),Z2472,Z2472⟩,⟨Z3445,Z6682,Z3445,Z3445⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4775 u78 78),(R (R Z7702 u28 28) u111 111),(R (R Z805 u78 78) u96 96)⟩,⟨Z1788,(R Z5311 u124 124),Z1788,Z1788⟩,⟨(R u53 Z2736 53),(R Z5837 u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3696,(R Z6877 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R Z7157 u64 64),(R u68 Z162 68)⟩,⟨(R u86 Z1120 86),(R (R (R Z4886 u78 78) u112 112) u124 124),(R (R Z7851 u46 46) u64 64),(R u86 Z1120 86)⟩,⟨Z2010,(R Z5546 u106 106),Z2010,Z2010⟩,⟨(R u57 Z2947 57),Z6194,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4242 u124 124),(R Z7410 u64 64),(R u68 Z371 68)⟩,⟨Z1322,(R (R (R Z5013 u15 15) u106 106) u109 109),Z1322,Z1322⟩,⟨(R Z2237 u111 111),(R Z5692 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3244,(R Z6490 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z608,(R Z4648 u109 109),(R Z7596 u64 64),Z608⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z5251 u112 112),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2582,(R (R Z5779 u106 106) u120 120),Z2582,Z2582⟩,⟨Z3503,(R Z6727 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R Z885 u22 22),(R Z4793 u78 78),(R (R (R Z7731 u28 28) u64 64) u111 111),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),(R Z5360 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R Z5859 u120 120),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3735,Z6944,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R Z7021 u64 64),(R u1 Z12 1)⟩,⟨Z970,(R Z4840 u78 78),(R Z7768 u64 64),Z970⟩,⟨(R u53 Z1879 53),(R Z5382 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z5978,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4022 u78 78) u112 112),(R Z7238 u28 28),(R u65 Z208 65)⟩,⟨Z1160,(R (R Z4927 u15 15) u106 106),Z1160,Z1160⟩,⟨Z2057,(R (R Z5568 u112 112) u120 120),Z2057,Z2057⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6286,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4310,(R Z7449 u46 46),(R u65 Z431 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5035 u15 15) u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5722 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3341,Z6542,Z3341,Z3341⟩⟩,⟨⟨Z664,(R (R Z4712 u120 120) u124 124),(R Z7659 u64 64),Z664⟩,⟨(R u32 (R Z1627 u28 28) 32),(R Z5278 u112 112),(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨Z2668,(R Z5801 u112 112),Z2668,Z2668⟩,⟨Z3596,(R Z6782 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z7067 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4858 u78 78),(R (R Z7816 u64 64) u111 111),(R u68 Z1016 68)⟩,⟨Z1955,(R Z5401 u112 112),Z1955,Z1955⟩,⟨(R u57 Z2914 57),(R Z6058 u28 28),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,(R Z4066 u15 15),(R Z7303 u46 46),Z281⟩,⟨(R u32 Z1191 32),(R Z4951 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2105,Z5586,Z2105,Z2105⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6354,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4520,(R Z7476 u111 111),(R Z515 u15 15)⟩,⟨Z1479,(R (R Z5053 u15 15) u120 120),Z1479,Z1479⟩,⟨Z2404,(R Z5748 u120 120),Z2404,Z2404⟩,⟨Z3412,Z6634,Z3412,Z3412⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4744 u15 15) u78 78) u112 112),(R Z7687 u64 64),(R Z753 u111 111)⟩,⟨Z1734,(R Z5297 u112 112),Z1734,Z1734⟩,⟨(R u53 Z2721 53),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3649,(R (R Z6838 u28 28) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R (R Z7124 u28 28) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1104 86),(R Z4874 u78 78),(R Z7838 u46 46),(R u86 Z1104 86)⟩,⟨Z1977,(R Z5532 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2935 121),Z6146,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4198,(R Z7380 u111 111),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R Z4998 u15 15) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z5676 u120 120),Z2198,Z2198⟩,⟨Z3205,(R Z6434 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z577 68),(R Z4610 u124 124),(R Z7560 u64 64),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),(R Z5225 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5766 u106 106) u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,(R (R Z6690 u46 46) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4779 u78 78),(R (R Z7711 u28 28) u64 64),(R (R Z809 u96 96) u112 112)⟩,⟨Z1802,(R Z5330 u106 106),Z1802,Z1802⟩,⟨(R u117 Z2740 117),(R Z5842 u112 112),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3713,(R Z6883 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3982 u78 78),(R Z7162 u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1125 86),(R (R Z4890 u78 78) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2024 u111 111),(R Z5551 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2951 57),(R Z6218 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4266,(R Z7423 u28 28),(R u68 Z378 68)⟩,⟨Z1328,(R (R (R Z5018 u15 15) u106 106) u124 124),Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z5699 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3260 u111 111),(R Z6495 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4662 u112 112) u124 124),(R Z7615 u111 111),(R Z620 u15 15)⟩,⟨(R u27 Z1566 27),Z5259,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2609,(R (R Z5784 u106 106) u120 120),Z2609,Z2609⟩,⟨Z3540,(R Z6737 u28 28),Z3540,Z3540⟩⟩,⟨⟨(R u86 Z897 86),(R Z4797 u78 78),(R Z7737 u46 46),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z5364,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R (R Z5863 u120 120) u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3741,(R Z6967 u46 46),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7030 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z4846 u78 78) u124 124),(R Z7784 u111 111),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z5388,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),Z5994,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4036 u78 78) u120 120),(R Z7256 u64 64),(R u65 Z218 65)⟩,⟨Z1165,(R Z4935 u15 15),Z1165,Z1165⟩,⟨(R Z2079 u120 120),Z5572,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3036 121),(R Z6306 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z456,(R Z4382 u106 106),Z7455,Z456⟩,⟨Z1447,(R (R Z5041 u15 15) u112 112),Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R (R Z5728 u109 109) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3355,(R Z6558 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R Z676 u46 46),(R Z4726 u124 124),(R Z7672 u64 64),(R Z676 u46 46)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5283,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2675,Z5806,Z2675,Z2675⟩,⟨Z3616,(R Z6789 u46 46),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3840,Z7077,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4862 u78 78) u106 106),Z7821,(R u53 Z1039 53)⟩,⟨Z1963,(R Z5408 u120 120),Z1963,Z1963⟩,⟨(R u57 Z2920 57),(R Z6100 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4084 u15 15) u106 106),Z7330,(R Z306 u15 15)⟩,⟨(R u86 Z1209 86),(R (R Z4971 u15 15) u109 109),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2138,Z5662,Z2138,Z2138⟩,⟨Z3158,Z6378,Z3158,Z3158⟩⟩,⟨⟨(R Z540 u91 91),Z4552,(R Z7480 u111 111),(R Z540 u91 91)⟩,⟨Z1496,Z5194,Z1496,Z1496⟩,⟨Z2412,(R (R Z5753 u106 106) u109 109),Z2412,Z2412⟩,⟨Z3418,(R Z6650 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4748 u15 15) u78 78) u124 124),(R Z7692 u28 28),(R Z757 u111 111)⟩,⟨Z1761,Z5301,Z1761,Z1761⟩,⟨(R u53 Z2725 53),(R Z5823 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R Z6845 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,Z7131,(R u4 Z152 4)⟩,⟨(R u86 Z1110 86),(R (R Z4878 u78 78) u109 109),(R (R Z7843 u46 46) u111 111),(R u86 Z1110 86)⟩,⟨Z1995,Z5536,Z1995,Z1995⟩,⟨(R u121 Z2939 121),Z6162,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4215 u106 106),Z7386,(R u4 Z347 4)⟩,⟨Z1288,(R Z5003 u15 15),Z1288,Z1288⟩,⟨Z2217,(R (R Z5680 u109 109) u112 112),Z2217,Z2217⟩,⟨Z3209,Z6454,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z586 68),(R Z4632 u109 109),(R Z7574 u46 46),(R u68 Z586 68)⟩,⟨Z1533,Z5229,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3488,(R (R Z6700 u46 46) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),(R Z4783 u78 78),(R (R Z7720 u28 28) u111 111),(R u1 Z817 1)⟩,⟨Z1813,(R Z5336 u120 120),Z1813,Z1813⟩,⟨(R u117 Z2745 117),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,Z6910,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3987 u78 78),(R Z7168 u46 46),(R u68 Z170 68)⟩,⟨Z1129,(R (R Z4894 u78 78) u120 120),Z1129,Z1129⟩,⟨(R Z2028 u111 111),(R Z5556 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2955 57),Z6234,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4274 u106 106),(R Z7433 u64 64),(R u1 Z392 1)⟩,⟨Z1337,(R (R Z5022 u15 15) u112 112),Z1337,Z1337⟩,⟨Z2247,(R Z5705 u124 124),Z2247,Z2247⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6510 u28 28),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4678 u120 120),(R (R Z7629 u46 46) u64 64),(R Z646 u78 78)⟩,⟨Z1594,(R Z5265 u124 124),Z1594,Z1594⟩,⟨Z2623,(R Z5788 u106 106),Z2623,Z2623⟩,⟨Z3566,(R Z6744 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z914,(R (R Z4816 u78 78) u106 106),(R Z7747 u64 64),Z914⟩,⟨(R u68 Z1848 68),(R Z5369 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z5867 u124 124),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3759,Z6976,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7038,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4850 u78 78),(R (R Z7795 u64 64) u111 111),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R (R Z5393 u109 109) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2857 u120 120),(R Z6014 u46 46),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z243,(R (R Z4040 u78 78) u124 124),(R Z7282 u64 64),Z243⟩,⟨Z1177,(R Z4943 u15 15),Z1177,Z1177⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R Z3073 u64 64),Z6322,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z464,(R Z4406 u120 120),(R Z7460 u64 64),Z464⟩,⟨Z1464,(R Z5045 u15 15),Z1464,Z1464⟩,⟨(R (R (R Z2395 u106 106) u109 109) u112 112),(R Z5733 u112 112),(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R (R Z2395 u106 106) u109 109) u112 112)⟩,⟨Z3373,Z6578,Z3373,Z3373⟩⟩,⟨⟨Z736,(R (R Z4734 u15 15) u78 78),Z7676,Z736⟩,⟨(R u65 Z1689 65),(R (R Z5288 u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,(R (R Z5811 u120 120) u124 124),Z2684,Z2684⟩,⟨Z3632,Z6823,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R Z7081 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4866 u78 78) u106 106),(R (R Z7827 u46 46) u111 111),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1968,(R Z5413 u120 120),Z1968,Z1968⟩,⟨(R u57 Z2927 57),Z6114,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z322,(R (R Z4106 u15 15) u120 120),(R Z7344 u28 28),Z322⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4975 u15 15) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2157 u46 46),(R Z5666 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6394,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4574 u106 106) u120 120),(R Z7484 u46 46),Z546⟩,⟨Z1500,Z5199,Z1500,Z1500⟩,⟨(R Z2426 u15 15),(R (R Z5757 u106 106) u120 120),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3427,Z6666,Z3427,Z3427⟩⟩,⟨⟨(R u32 Z774 32),(R Z4770 u78 78),(R (R Z7696 u28 28) u64 64),(R u32 Z774 32)⟩,⟨Z1765,(R (R Z5307 u120 120) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2731 53),(R (R Z5833 u109 109) u120 120),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3689,(R Z6870 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,Z7139,(R u4 Z157 4)⟩,⟨(R u86 Z1116 86),(R (R Z4882 u78 78) u109 109),(R (R Z7847 u64 64) u111 111),(R u86 Z1116 86)⟩,⟨Z2003,(R Z5542 u106 106),Z2003,Z2003⟩,⟨(R u121 Z2943 121),Z6178,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R Z7393 u46 46),(R u68 Z361 68)⟩,⟨(R Z1311 u28 28),(R (R Z5009 u15 15) u124 124),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2225,(R Z5688 u112 112),Z2225,Z2225⟩,⟨(R Z3234 u64 64),Z6474,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4638 u109 109) u124 124),(R (R Z7584 u28 28) u46 46),(R u68 Z592 68)⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5774 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,(R Z6712 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4789 u78 78) u106 106),(R (R Z7726 u28 28) u64 64),(R u65 Z851 65)⟩,⟨Z1817,Z5354,Z1817,Z1817⟩,⟨(R u117 Z2751 117),(R Z5852 u112 112),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3729,Z6930,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4001 u78 78),Z7173,(R u68 Z174 68)⟩,⟨Z1137,(R (R Z4899 u78 78) u120 120),Z1137,Z1137⟩,⟨Z2033,(R Z5560 u109 109),Z2033,Z2033⟩,⟨(R u121 Z2981 121),(R Z6250 u28 28),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R Z7439 u28 28),(R u65 Z415 65)⟩,⟨(R u27 Z1352 27),(R (R Z5026 u15 15) u124 124),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2256,(R (R Z5710 u106 106) u112 112),Z2256,Z2256⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z6518 u28 28) u46 46),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4689,(R Z7634 u28 28),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5269 u106 106) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2645,(R (R Z5793 u109 109) u124 124),Z2645,Z2645⟩,⟨Z3575,(R Z6763 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u27 Z935 27),(R Z4820 u78 78),(R Z7758 u64 64),(R u27 Z935 27)⟩,⟨(R u68 Z1857 68),(R Z5373 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),(R Z5871 u120 120),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3763,(R (R Z6988 u28 28) u46 46),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7008 u64 64),(R u1 Z7 1)⟩,⟨(R Z967 u91 91),(R Z4825 u78 78),(R (R Z7763 u46 46) u111 111),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z5378 u106 106) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),Z5966,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4019 u78 78) u109 109),Z7225,(R u65 Z202 65)⟩,⟨Z1154,(R Z4921 u15 15),Z1154,Z1154⟩,⟨Z2052,(R Z5565 u109 109),Z2052,Z2052⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6274,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4306,Z7444,(R u65 Z427 65)⟩,⟨(R u27 Z1367 27),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z5719,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3331,(R (R Z6530 u28 28) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z658,(R (R Z4709 u120 120) u124 124),(R (R Z7642 u28 28) u64 64),Z658⟩,⟨(R u32 Z1609 32),(R Z5275 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2665,(R (R Z5798 u112 112) u120 120),Z2665,Z2665⟩,⟨Z3593,(R Z6775 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7058,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z4855 u78 78) u120 120),(R Z7807 u64 64),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),(R Z5398 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2883 u64 64),Z6038,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4048 u78 78),Z7297,(R u86 Z264 86)⟩,⟨Z1182,(R (R Z4948 u15 15) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5582 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6342,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4498 u120 120),(R Z7473 u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨Z1473,(R Z5050 u15 15),Z1473,Z1473⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z5740 u124 124),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3385,Z6622,Z3385,Z3385⟩⟩,⟨⟨Z745,(R (R (R Z4741 u15 15) u78 78) u106 106),(R (R Z7684 u46 46) u64 64),Z745⟩,⟨Z1706,(R (R Z5294 u112 112) u120 120),Z1706,Z1706⟩,⟨(R Z2716 u124 124),Z5816,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3644,(R Z6832 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3864,(R Z7119 u28 28),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4871 u78 78),Z7835,(R u117 Z1067 117)⟩,⟨Z1974,Z5523,Z1974,Z1974⟩,⟨(R u121 Z2932 121),Z6130,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,(R Z4118 u15 15),(R Z7358 u46 46),Z334⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4993 u15 15),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2194,(R Z5671 u106 106),Z2194,Z2194⟩,⟨Z3199,Z6422,Z3199,Z3199⟩⟩,⟨⟨(R u4 Z561 4),(R Z4587 u106 106),(R Z7513 u28 28),(R u4 Z561 4)⟩,⟨Z1507,Z5207,Z1507,Z1507⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5763 u106 106) u109 109),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3446,Z6683,Z3446,Z3446⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4776 u78 78) u109 109),(R Z7703 u28 28),(R (R Z806 u78 78) u112 112)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R Z5838 u112 112),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3697,(R Z6879 u46 46),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R Z7159 u46 46),(R u68 Z163 68)⟩,⟨(R u86 Z1121 86),(R (R Z4887 u78 78) u112 112),(R (R Z7852 u64 64) u111 111),(R u86 Z1121 86)⟩,⟨Z2013,(R (R Z5547 u106 106) u120 120),Z2013,Z2013⟩,⟨(R u57 Z2948 57),Z6206,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4246,Z7418,(R u68 Z372 68)⟩,⟨Z1325,(R (R (R Z5014 u15 15) u106 106) u112 112),Z1325,Z1325⟩,⟨(R Z2238 u111 111),Z5693,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3246,(R Z6492 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z609,(R Z4651 u112 112),(R Z7601 u46 46),Z609⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5255 u124 124),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2585,(R (R Z5780 u106 106) u124 124),Z2585,Z2585⟩,⟨Z3505,(R Z6730 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z887 u22 22),(R Z4794 u78 78),(R (R Z7732 u28 28) u64 64),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),Z5361,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R Z5860 u124 124),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3737,(R Z6945 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,Z7025,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z4841 u78 78) u109 109),Z7770,(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z5383 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),Z5982,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4024 u78 78) u112 112),(R (R Z7244 u28 28) u46 46),(R u65 Z212 65)⟩,⟨Z1161,(R (R Z4929 u15 15) u109 109),Z1161,Z1161⟩,⟨Z2060,(R (R Z5569 u112 112) u124 124),Z2060,Z2060⟩,⟨(R u57 Z3013 57),Z6294,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,Z4311,(R Z7450 u111 111),Z436⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5038 u15 15) u112 112) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5723,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3351,Z6546,Z3351,Z3351⟩⟩,⟨⟨Z666,(R Z4714 u120 120),(R Z7663 u46 46),Z666⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5280,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2671,Z5802,Z2671,Z2671⟩,⟨Z3613,Z6783,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z7071 u28 28),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4859 u78 78) u106 106),(R Z7817 u64 64),Z1023⟩,⟨Z1957,(R Z5402 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2916 57),Z6078,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z291,(R Z4068 u15 15),(R Z7304 u111 111),Z291⟩,⟨(R u32 Z1200 32),(R Z4967 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),(R Z5653 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6358 u28 28),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z523,(R Z4524 u109 109),Z7477,Z523⟩,⟨Z1481,(R (R Z5054 u15 15) u124 124),Z1481,Z1481⟩,⟨Z2406,(R Z5749 u120 120),Z2406,Z2406⟩,⟨Z3413,(R Z6638 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4745 u15 15) u78 78),(R Z7688 u28 28),(R Z754 u111 111)⟩,⟨Z1735,Z5298,Z1735,Z1735⟩,⟨(R u53 Z2722 53),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,Z6842,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R Z7126 u28 28),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4875 u78 78),(R (R Z7839 u46 46) u64 64),(R u86 Z1105 86)⟩,⟨Z1982,Z5533,Z1982,Z1982⟩,⟨(R u121 Z2936 121),Z6150,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4206,Z7381,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z4999 u15 15) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z5677 u124 124),Z2207,Z2207⟩,⟨Z3206,(R Z6438 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z580 68),Z4620,(R (R Z7565 u64 64) u111 111),(R u68 Z580 68)⟩,⟨(R u32 Z1516 32),Z5226,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5767 u106 106) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R Z6694 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4780 u78 78) u120 120),(R (R Z7715 u28 28) u111 111),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1803,Z5331,Z1803,Z1803⟩,⟨(R u117 Z2741 117),(R (R Z5843 u112 112) u120 120),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3715,(R Z6897 u46 46),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3984 u78 78),(R Z7163 u46 46),(R u68 Z167 68)⟩,⟨(R u86 Z1126 86),(R (R Z4891 u78 78) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2025 u111 111),(R Z5552 u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2952 57),(R Z6222 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4267,Z7424,(R u68 Z379 68)⟩,⟨Z1330,(R (R Z5019 u15 15) u106 106),Z1330,Z1330⟩,⟨Z2242,(R (R Z5702 u120 120) u124 124),Z2242,Z2242⟩,⟨(R Z3261 u111 111),(R Z6497 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4664 u112 112) u124 124),Z7621,(R Z621 u15 15)⟩,⟨Z1568,(R Z5260 u109 109),Z1568,Z1568⟩,⟨Z2610,(R (R Z5785 u106 106) u120 120),Z2610,Z2610⟩,⟨Z3550,Z6738,Z3550,Z3550⟩⟩,⟨⟨(R u86 Z901 86),(R Z4798 u78 78),(R Z7738 u111 111),(R u86 Z901 86)⟩,⟨(R u4 Z1836 4),(R Z5365 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R Z5864 u120 120),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3750,Z6969,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R (R Z7033 u46 46) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z4847 u78 78),(R Z7788 u111 111),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5389,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),Z6002,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4037 u78 78) u124 124),Z7272,(R u65 Z219 65)⟩,⟨Z1167,(R Z4938 u15 15),Z1167,Z1167⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5573 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z3037 121),Z6310,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z459,(R Z4393 u112 112),Z7456,Z459⟩,⟨Z1450,(R Z5042 u15 15),Z1450,Z1450⟩,⟨(R Z2319 u46 46),(R (R Z5729 u109 109) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3357,Z6562,Z3357,Z3357⟩⟩,⟨⟨Z732,Z4729,Z7673,Z732⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5284,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2677,(R Z5807 u120 120),Z2677,Z2677⟩,⟨Z3617,(R Z6790 u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3841,(R Z7078 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4863 u78 78) u106 106),(R Z7822 u64 64),(R u53 Z1041 53)⟩,⟨Z1964,Z5410,Z1964,Z1964⟩,⟨(R u57 Z2921 57),Z6102,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z316,(R Z4088 u15 15),(R Z7339 u46 46),Z316⟩,⟨(R u86 Z1211 86),(R (R Z4972 u15 15) u112 112),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2140,(R Z5663 u106 106),Z2140,Z2140⟩,⟨(R (R Z3179 u46 46) u64 64),Z6382,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4562 u106 106) u112 112),Z7481,Z541⟩,⟨Z1497,Z5196,Z1497,Z1497⟩,⟨Z2413,(R (R Z5754 u106 106) u112 112),Z2413,Z2413⟩,⟨Z3422,Z6654,Z3422,Z3422⟩⟩,⟨⟨Z758,(R (R Z4749 u15 15) u78 78),(R (R Z7693 u28 28) u46 46),Z758⟩,⟨(R Z1762 u106 106),Z5302,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),(R (R Z5828 u109 109) u120 120),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,(R Z6847 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R Z7133 u46 46),(R u4 Z153 4)⟩,⟨(R u86 Z1113 86),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z7844 u46 46),(R u86 Z1113 86)⟩,⟨Z1998,Z5537,Z1998,Z1998⟩,⟨(R u121 Z2940 121),(R Z6166 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4220,(R Z7387 u64 64),(R u4 Z351 4)⟩,⟨Z1296,(R (R Z5004 u15 15) u109 109),Z1296,Z1296⟩,⟨Z2219,(R (R Z5684 u109 109) u124 124),Z2219,Z2219⟩,⟨Z3211,Z6462,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4633 u109 109) u120 120),Z7576,(R u68 Z587 68)⟩,⟨(R u86 Z1535 86),Z5230,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,(R Z6702 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R Z4785 u78 78),(R (R Z7722 u28 28) u64 64),(R u65 Z840 65)⟩,⟨Z1814,(R Z5337 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2747 117),(R (R Z5848 u112 112) u120 120),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,(R Z6914 u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3988 u78 78),(R (R Z7169 u46 46) u64 64),(R u68 Z171 68)⟩,⟨Z1132,(R (R Z4895 u78 78) u124 124),Z1132,Z1132⟩,⟨(R Z2029 u111 111),Z5557,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2956 57),Z6238,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4282 u109 109),(R Z7434 u28 28),(R u1 Z398 1)⟩,⟨Z1338,(R Z5023 u15 15),Z1338,Z1338⟩,⟨Z2248,(R Z5706 u124 124),Z2248,Z2248⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6513 u28 28),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4682 u124 124),(R (R Z7631 u64 64) u111 111),(R (R Z647 u78 78) u109 109)⟩,⟨Z1595,Z5266,Z1595,Z1595⟩,⟨Z2634,(R (R Z5789 u109 109) u112 112),Z2634,Z2634⟩,⟨Z3570,(R Z6745 u111 111),Z3570,Z3570⟩⟩,⟨⟨Z917,(R Z4817 u78 78),(R Z7753 u64 64),Z917⟩,⟨(R u68 Z1851 68),(R Z5370 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z5868,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3760,(R Z6978 u46 46),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7042 u28 28),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R Z4851 u78 78) u109 109),Z7797,(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),(R (R Z5394 u109 109) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2872,(R Z6018 u111 111),Z2872,Z2872⟩⟩,⟨⟨(R Z249 u22 22),(R Z4044 u78 78),(R Z7286 u64 64),(R Z249 u22 22)⟩,⟨Z1178,(R (R Z4944 u15 15) u109 109),Z1178,Z1178⟩,⟨(R u57 Z2086 57),(R Z5577 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6326,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z469,(R Z4410 u124 124),(R Z7464 u46 46),Z469⟩,⟨Z1469,(R Z5046 u15 15),Z1469,Z1469⟩,⟨(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R Z5734 u112 112) u120 120),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112)⟩,⟨Z3375,(R Z6586 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z737,(R (R Z4735 u15 15) u78 78),(R Z7677 u64 64),Z737⟩,⟨(R u65 Z1692 65),(R (R Z5289 u109 109) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2689,(R Z5812 u120 120),Z2689,Z2689⟩,⟨Z3633,(R Z6825 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R Z7107 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4867 u78 78) u106 106),(R (R Z7831 u64 64) u111 111),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1970,(R Z5414 u120 120),Z1970,Z1970⟩,⟨(R u57 Z2928 57),Z6118,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z327,(R (R Z4108 u15 15) u120 120),(R (R Z7349 u28 28) u46 46),Z327⟩,⟨(R u57 Z1242 57),(R (R Z4976 u15 15) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R Z5667 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3183 u46 46),Z6402,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4578 u106 106) u124 124),(R (R Z7485 u46 46) u64 64),(R u4 Z548 4)⟩,⟨(R u32 Z1501 32),(R Z5200 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2459,(R (R Z5758 u106 106) u124 124),Z2459,Z2459⟩,⟨Z3428,(R Z6670 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u32 Z777 32),(R Z4772 u78 78),(R Z7699 u28 28),(R u32 Z777 32)⟩,⟨Z1770,(R Z5308 u120 120),Z1770,Z1770⟩,⟨(R u53 Z2732 53),(R (R Z5834 u109 109) u120 120),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3690,(R Z6873 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R Z7144 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1117 86),(R (R Z4883 u78 78) u112 112),(R Z7848 u64 64),(R u86 Z1117 86)⟩,⟨Z2004,(R (R Z5543 u106 106) u109 109),Z2004,Z2004⟩,⟨(R u121 Z2944 121),Z6182,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4235,(R (R Z7394 u46 46) u64 64),(R u68 Z365 68)⟩,⟨(R Z1314 u28 28),(R Z5010 u15 15),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2230,(R (R Z5689 u112 112) u120 120),Z2230,Z2230⟩,⟨(R Z3235 u64 64),(R Z6478 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4640 u109 109) u124 124),(R Z7586 u28 28),Z599⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5234,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2560,(R (R Z5776 u106 106) u124 124),Z2560,Z2560⟩,⟨Z3498,Z6716,Z3498,Z3498⟩⟩,⟨⟨Z859,(R Z4790 u78 78),(R (R (R Z7727 u28 28) u46 46) u111 111),Z859⟩,⟨Z1818,(R Z5355 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z5856,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3730,Z6934,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z175,(R Z4003 u78 78),(R Z7191 u28 28),Z175⟩,⟨Z1146,(R (R Z4900 u78 78) u120 120),Z1146,Z1146⟩,⟨Z2036,(R Z5561 u109 109),Z2036,Z2036⟩,⟨Z2999,Z6254,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),(R Z4297 u120 120),(R (R Z7440 u28 28) u46 46),(R u65 Z418 65)⟩,⟨(R u27 Z1355 27),(R Z5027 u15 15),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2258,(R (R Z5713 u106 106) u120 120),Z2258,Z2258⟩,⟨Z3317,(R (R Z6519 u28 28) u46 46),Z3317,Z3317⟩⟩,⟨⟨Z653,Z4691,(R Z7637 u28 28),Z653⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5270 u106 106) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2660,(R Z5794 u109 109),Z2660,Z2660⟩,⟨Z3577,Z6764,Z3577,Z3577⟩⟩,⟨⟨Z940,(R Z4821 u78 78),(R Z7759 u46 46),Z940⟩,⟨(R u68 Z1859 68),(R (R Z5374 u106 106) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z5872 u124 124),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3764,(R (R Z6991 u28 28) u64 64),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3782,(R Z7015 u64 64),(R u1 Z8 1)⟩,⟨(R Z968 u91 91),(R Z4838 u78 78),(R (R Z7765 u46 46) u64 64),(R Z968 u91 91)⟩,⟨Z1871,(R (R Z5379 u106 106) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z5970,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4020 u78 78) u109 109),(R Z7234 u46 46),(R u65 Z206 65)⟩,⟨Z1157,(R Z4923 u15 15),Z1157,Z1157⟩,⟨Z2053,(R Z5566 u112 112),Z2053,Z2053⟩,⟨(R u57 Z3010 57),(R Z6278 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4307,Z7447,(R u65 Z428 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5033 u15 15) u109 109) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5720,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3337,(R (R Z6531 u28 28) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z660,(R (R Z4710 u120 120) u124 124),(R Z7651 u64 64),Z660⟩,⟨(R u32 Z1614 32),(R Z5276 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,(R (R Z5799 u112 112) u124 124),Z2666,Z2666⟩,⟨Z3594,(R Z6778 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,Z7062,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R (R Z4856 u78 78) u124 124),(R Z7811 u64 64),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),(R (R Z5399 u112 112) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2884 u64 64),Z6042,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4056 u15 15),Z7301,(R u86 Z270 86)⟩,⟨(R u32 Z1187 32),(R (R Z4949 u15 15) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2100 57),(R Z5583 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4502 u124 124),Z7474,(R (R Z492 u78 78) u106 106)⟩,⟨Z1474,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1474,Z1474⟩,⟨Z2402,(R Z5743 u120 120),Z2402,Z2402⟩,⟨Z3386,(R Z6626 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z748,(R (R Z4742 u15 15) u78 78),(R Z7685 u111 111),Z748⟩,⟨Z1712,(R (R Z5295 u112 112) u124 124),Z1712,Z1712⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z5817 u109 109) u112 112),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3645,(R (R Z6835 u28 28) u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,(R Z7120 u28 28),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4872 u78 78) u120 120),(R Z7836 u64 64),(R u117 Z1069 117)⟩,⟨Z1975,(R Z5525 u112 112),Z1975,Z1975⟩,⟨(R u121 Z2933 121),Z6138,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4120 u15 15),(R Z7361 u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R Z4995 u15 15) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2195,(R Z5672 u109 109),Z2195,Z2195⟩,⟨Z3200,Z6426,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z564 4),Z4602,(R (R Z7521 u28 28) u64 64),(R u4 Z564 4)⟩,⟨Z1510,Z5223,Z1510,Z1510⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5764 u106 106) u109 109) u120 120),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3456,(R Z6685 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4777 u78 78) u112 112),(R (R Z7704 u28 28) u64 64),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1790,Z5328,Z1790,Z1790⟩,⟨(R u117 Z2738 117),(R (R Z5840 u112 112) u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3708,(R (R Z6880 u46 46) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3919,(R Z7160 u111 111),(R u68 Z164 68)⟩,⟨(R u86 Z1123 86),(R (R Z4888 u78 78) u112 112),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2016,(R (R Z5548 u106 106) u124 124),Z2016,Z2016⟩,⟨(R u57 Z2949 57),Z6210,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4258,Z7421,(R u68 Z373 68)⟩,⟨Z1326,(R (R Z5015 u15 15) u106 106),Z1326,Z1326⟩,⟨Z2239,(R Z5695 u124 124),Z2239,Z2239⟩,⟨(R Z3258 u111 111),(R Z6493 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z618,(R Z4655 u112 112),(R Z7602 u111 111),Z618⟩,⟨(R u32 Z1562 32),Z5257,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2607,(R Z5782 u106 106),Z2607,Z2607⟩,⟨Z3506,Z6732,Z3506,Z3506⟩⟩,⟨⟨Z888,(R (R Z4795 u78 78) u120 120),Z7735,Z888⟩,⟨(R u4 Z1831 4),Z5362,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R Z5861 u124 124),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3738,Z6961,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R Z7026 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z4842 u78 78) u112 112),(R Z7779 u111 111),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R Z5386 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),(R Z5986 u28 28),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4032 u78 78),(R (R Z7247 u28 28) u64 64),(R u65 Z213 65)⟩,⟨Z1163,(R (R Z4933 u15 15) u120 120),Z1163,Z1163⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5570 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6298,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z440,Z4378,Z7451,Z440⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5039 u15 15) u112 112) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5724,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3352,Z6550,Z3352,Z3352⟩⟩,⟨⟨Z669,(R Z4720 u120 120),(R Z7666 u64 64),Z669⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5281 u120 120),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2672,(R Z5803 u120 120),Z2672,Z2672⟩,⟨Z3614,Z6787,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z7072,Z35⟩,⟨(R u53 Z1036 53),(R (R (R Z4860 u78 78) u106 106) u109 109),Z7818,(R u53 Z1036 53)⟩,⟨Z1959,(R Z5404 u120 120),Z1959,Z1959⟩,⟨(R u57 Z2917 57),(R Z6086 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4080 u15 15),Z7305,(R Z302 u15 15)⟩,⟨(R u32 Z1202 32),(R Z4968 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),Z5654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6366,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z526,(R Z4540 u120 120),(R Z7478 u64 64),Z526⟩,⟨Z1485,(R (R Z5055 u15 15) u124 124),Z1485,Z1485⟩,⟨Z2407,(R Z5750 u124 124),Z2407,Z2407⟩,⟨Z3415,(R Z6642 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4746 u15 15) u78 78),(R Z7689 u28 28),(R Z755 u111 111)⟩,⟨Z1744,(R Z5299 u120 120),Z1744,Z1744⟩,⟨(R u53 Z2723 53),(R (R Z5821 u109 109) u112 112),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3671,Z6843,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R (R Z7127 u28 28) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1107 86),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R Z7841 u64 64) u111 111),(R u86 Z1107 86)⟩,⟨Z1984,(R Z5534 u109 109),Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R Z6154 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4213 u106 106),(R Z7384 u46 46),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5000 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z5678,Z2210,Z2210⟩,⟨Z3207,Z6442,Z3207,Z3207⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4621 u109 109) u112 112),(R Z7567 u28 28),(R u68 Z581 68)⟩,⟨Z1519,(R Z5227 u109 109),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5768 u106 106) u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,(R (R Z6697 u46 46) u64 64),Z3472,Z3472⟩⟩,⟨⟨Z811,(R (R Z4781 u78 78) u124 124),(R Z7718 u28 28),Z811⟩,⟨Z1805,(R Z5332 u109 109),Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R (R Z5844 u112 112) u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,(R Z6898 u111 111),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3985 u78 78),(R Z7164 u111 111),(R u68 Z168 68)⟩,⟨(R u86 Z1127 86),(R Z4892 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2026,Z5554,Z2026,Z2026⟩,⟨(R u57 Z2953 57),Z6226,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,Z4270,Z7428,Z387⟩,⟨Z1335,(R (R Z5020 u15 15) u106 106),Z1335,Z1335⟩,⟨Z2243,(R Z5703 u120 120),Z2243,Z2243⟩,⟨(R Z3263 u111 111),(R Z6498 u28 28),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z637,(R Z4670 u112 112),(R Z7622 u64 64),Z637⟩,⟨(R u27 Z1571 27),(R Z5261 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2611,(R (R Z5786 u106 106) u124 124),Z2611,Z2611⟩,⟨Z3563,Z6740,Z3563,Z3563⟩⟩,⟨⟨(R u86 Z903 86),(R Z4814 u78 78),(R Z7740 u64 64),(R u86 Z903 86)⟩,⟨(R u4 Z1837 4),(R Z5366 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),(R Z5865 u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3756,(R Z6970 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R (R Z7035 u64 64) u111 111),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z4848 u78 78),Z7789,(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R (R Z5390 u109 109) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),Z6006,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,(R (R Z4038 u78 78) u124 124),(R Z7275 u111 111),Z225⟩,⟨Z1169,(R Z4941 u15 15),Z1169,Z1169⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5574 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z3039 121),Z6314,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z461,(R Z4395 u112 112),(R Z7457 u46 46),Z461⟩,⟨Z1453,(R (R Z5043 u15 15) u120 120),Z1453,Z1453⟩,⟨(R Z2320 u46 46),(R Z5730 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3359,(R Z6566 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z733,Z4730,(R Z7674 u46 46),Z733⟩,⟨Z1659,(R (R Z5285 u109 109) u112 112),Z1659,Z1659⟩,⟨Z2678,(R Z5808 u124 124),Z2678,Z2678⟩,⟨Z3619,Z6791,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R Z7079 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4864 u78 78) u106 106) u120 120),(R Z7824 u111 111),(R u53 Z1043 53)⟩,⟨Z1965,Z5411,Z1965,Z1965⟩,⟨(R u57 Z2922 57),Z6106,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z317,(R (R Z4092 u15 15) u109 109),(R Z7342 u64 64),Z317⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4973 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2145,(R (R Z5664 u106 106) u109 109),Z2145,Z2145⟩,⟨(R Z3180 u64 64),(R Z6386 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4564 u106 106) u112 112),(R Z7482 u64 64),(R Z543 u91 91)⟩,⟨Z1498,Z5197,Z1498,Z1498⟩,⟨Z2415,(R Z5755 u106 106),Z2415,Z2415⟩,⟨Z3424,(R Z6658 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4750 u15 15) u78 78),(R (R Z7694 u28 28) u111 111),(R u32 Z770 32)⟩,⟨(R Z1763 u106 106),(R Z5303 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2728 53),(R Z5831 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R Z6862 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R Z7134 u111 111),(R u4 Z154 4)⟩,⟨(R u86 Z1114 86),(R (R (R Z4880 u78 78) u109 109) u124 124),(R (R Z7845 u46 46) u64 64),(R u86 Z1114 86)⟩,⟨Z2000,(R Z5538 u120 120),Z2000,Z2000⟩,⟨(R u121 Z2941 121),Z6170,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4222 u109 109),(R Z7388 u46 46),(R u4 Z352 4)⟩,⟨Z1305,(R (R Z5005 u15 15) u112 112),Z1305,Z1305⟩,⟨Z2223,(R Z5686 u109 109),Z2223,Z2223⟩,⟨(R Z3232 u64 64),Z6466,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4635 u109 109) u120 120),(R Z7577 u64 64),(R u68 Z589 68)⟩,⟨(R u86 Z1544 86),(R Z5231 u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5772 u106 106) u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,(R (R Z6706 u64 64) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),(R Z4787 u78 78),(R (R Z7723 u28 28) u46 46),(R u65 Z843 65)⟩,⟨Z1815,Z5338,Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R (R Z5850 u112 112) u124 124),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,(R Z6916 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3994 u78 78),(R (R Z7171 u64 64) u111 111),(R u68 Z172 68)⟩,⟨Z1134,(R Z4896 u78 78),Z1134,Z1134⟩,⟨Z2030,Z5558,Z2030,Z2030⟩,⟨(R u121 Z2977 121),Z6242,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4284 u109 109),(R Z7435 u28 28),(R u1 Z401 1)⟩,⟨Z1339,(R Z5024 u15 15),Z1339,Z1339⟩,⟨Z2249,Z5707,Z2249,Z2249⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6514 u28 28),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4685,(R Z7632 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1599,Z5267,Z1599,Z1599⟩,⟨Z2635,(R Z5791 u109 109),Z2635,Z2635⟩,⟨Z3572,(R Z6747 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z4818 u78 78) u109 109),Z7754,(R u27 Z922 27)⟩,⟨(R u68 Z1853 68),Z5371,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z5869 u120 120) u124 124),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3761,(R Z6981 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7052 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R (R Z4852 u78 78) u112 112),Z7801,(R u68 Z1006 68)⟩,⟨Z1924,(R Z5395 u109 109),Z1924,Z1924⟩,⟨Z2878,Z6022,Z2878,Z2878⟩⟩,⟨⟨Z250,(R Z4045 u78 78),(R (R Z7289 u46 46) u64 64),Z250⟩,⟨Z1179,(R (R Z4945 u15 15) u112 112),Z1179,Z1179⟩,⟨(R u57 Z2089 57),(R Z5578 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6330,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4414,(R Z7467 u64 64),(R Z487 u78 78)⟩,⟨Z1470,(R (R Z5047 u15 15) u120 120),Z1470,Z1470⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R Z5735 u112 112) u124 124),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112)⟩,⟨Z3376,Z6594,Z3376,Z3376⟩⟩,⟨⟨Z739,(R (R Z4737 u15 15) u78 78),Z7680,Z739⟩,⟨(R u65 Z1698 65),(R Z5291 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5813 u120 120),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3635,(R Z6828 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R Z7114 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4868 u78 78) u109 109),(R Z7832 u64 64),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1971,(R Z5416 u124 124),Z1971,Z1971⟩,⟨(R u57 Z2929 57),Z6122,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z328,(R (R Z4110 u15 15) u124 124),(R (R Z7352 u28 28) u64 64),Z328⟩,⟨(R u57 Z1244 57),(R Z4977 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2161 u46 46),(R (R Z5668 u106 106) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3196,(R Z6406 u28 28),Z3196,Z3196⟩⟩,⟨⟨(R u4 Z551 4),(R Z4582 u106 106),(R (R Z7487 u64 64) u111 111),(R u4 Z551 4)⟩,⟨(R u32 Z1503 32),(R Z5201 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2461,(R Z5760 u106 106),Z2461,Z2461⟩,⟨Z3430,(R Z6674 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u32 Z778 32),(R Z4773 u78 78),(R Z7700 u28 28),(R u32 Z778 32)⟩,⟨Z1782,(R Z5309 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2734 53),(R (R Z5835 u109 109) u124 124),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3691,(R Z6874 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R Z7151 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1118 86),(R (R Z4884 u78 78) u112 112),(R (R Z7849 u46 46) u111 111),(R u86 Z1118 86)⟩,⟨Z2007,(R (R Z5544 u106 106) u112 112),Z2007,Z2007⟩,⟨(R u121 Z2945 121),Z6186,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4238 u120 120),(R (R Z7396 u64 64) u111 111),(R u68 Z366 68)⟩,⟨Z1317,(R Z5011 u15 15),Z1317,Z1317⟩,⟨Z2235,(R (R Z5690 u112 112) u124 124),Z2235,Z2235⟩,⟨Z3237,(R Z6482 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z605,(R Z4645 u109 109),(R (R Z7587 u28 28) u64 64),Z605⟩,⟨(R u32 Z1555 32),(R Z5248 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,(R Z5777 u106 106),Z2576,Z2576⟩,⟨Z3500,Z6719,Z3500,Z3500⟩⟩,⟨⟨Z864,(R (R Z4791 u78 78) u109 109),(R (R Z7728 u28 28) u46 46),Z864⟩,⟨(R u4 Z1822 4),(R Z5356 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R (R Z5857 u120 120) u124 124),Z2753,Z2753⟩,⟨Z3732,Z6940,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4008 u78 78),Z7197,(R u1 Z176 1)⟩,⟨Z1150,(R (R Z4901 u78 78) u124 124),Z1150,Z1150⟩,⟨Z2038,(R (R Z5562 u109 109) u120 120),Z2038,Z2038⟩,⟨(R u57 Z3000 57),Z6258,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4298 u120 120),(R (R Z7441 u28 28) u111 111),(R u65 Z421 65)⟩,⟨(R u27 Z1358 27),(R Z5028 u15 15),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2264,(R Z5716 u106 106),Z2264,Z2264⟩,⟨Z3319,(R (R Z6521 u28 28) u111 111),Z3319,Z3319⟩⟩,⟨⟨Z654,(R Z4694 u120 120),(R (R Z7639 u28 28) u46 46),Z654⟩,⟨(R Z1603 u96 96),(R Z5271 u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2661,(R Z5795 u109 109),Z2661,Z2661⟩,⟨Z3579,(R Z6768 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z956,(R (R Z4822 u78 78) u120 120),(R Z7760 u111 111),Z956⟩,⟨(R u68 Z1860 68),(R (R Z5375 u106 106) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z5954,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3775,(R Z7000 u64 64),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35716 ok35716)
