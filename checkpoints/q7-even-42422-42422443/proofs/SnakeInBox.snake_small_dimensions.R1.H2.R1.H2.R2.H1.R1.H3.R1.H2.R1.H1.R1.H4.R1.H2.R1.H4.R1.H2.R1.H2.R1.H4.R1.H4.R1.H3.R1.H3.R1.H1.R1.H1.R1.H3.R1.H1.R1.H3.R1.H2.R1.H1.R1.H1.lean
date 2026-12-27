import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37835 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 828750301896310798) (lf 90117)) (node (lf 11208532131) (lf 126452159528965) (lf 999902483717783608) (lf 11208532131)) (node (lf 1630279) (lf 6443188268) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 1026938370838528086) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384593) (lf 3260777) (lf 140752387735572) (lf 1384593)) (node (lf 1400971) (lf 1035926877187244060) (lf 1400971) (lf 1400971)) (node (lf 121509793849485) (lf 1144009971320225838) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958119) (lf 1022401787740766228) (lf 1958119) (lf 1958119))) (node (node (lf 14026940557) (lf 810734803271188510) (lf 828753601639153702) (lf 14026940557)) (node (lf 103916265447589) (lf 8322482204) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1035941170838618166) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 1022413883576811558) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416458905) (lf 1144013270325116980) (lf 140753058922600) (lf 12416458905)) (node (lf 4094009373) (lf 86869472395294) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769417) (lf 9371981929517390020684) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 124809335406672) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3391821) (lf 7010591488410552565774) (lf 1204359)) (node (lf 1026913085091496068) (lf 810734797835190300) (lf 140752253812792) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 139646433460268) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 139646433460314) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3449251) (lf 1153012774138593302) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 954875276826345500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1144013269854765108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919785) (lf 1022413882503069718) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161207443) (lf 1144001175697211422) (lf 140749300826160) (lf 14161207443)) (node (lf 31339772796951) (lf 1144001175226777630) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771093) (lf 117656066375734) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781975) (lf 1022424879364341808) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 112159112298572) (lf 8560081975002093977638) (lf 15944730714125)) (node (lf 69823216672799) (lf 1026916379263352876) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832795852) (lf 9371909873022863589454) (lf 14832795852) (lf 14832795852)) (node (lf 3227925) (lf 720657313635139596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3473751) (lf 720658413683654676) (lf 1351813)) (node (lf 1035920284480454790) (lf 112155286667292) (lf 1153049060572987452) (lf 1035920284480454790)) (node (lf 15638012103) (lf 7822338317239982850094) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1022399588180606988) (lf 909355) (lf 909355))) (node (node (lf 112159850864772) (lf 3441023) (lf 140752387751958) (lf 112159850864772)) (node (lf 8781505959783715618958) (lf 113258019799068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 963869282344288308) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 846761398985261082) (lf 974965) (lf 974965))) (node (node (lf 954846693886673028) (lf 139646903238700) (lf 122058408460348) (lf 954846693886673028)) (node (lf 3825655849) (lf 954849988058726430) (lf 3825655849) (lf 3825655849)) (node (lf 12618104419007622332438) (lf 126451891093558) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585663037500) (lf 124809335210040) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 105014166282395) (lf 1144030862511161428) (lf 999917875672842278) (lf 105014166282395)) (node (lf 175925887434800) (lf 116553870131244) (lf 175925887434800) (lf 175925887434800)) (node (lf 23623114840) (lf 963886874530332756) (lf 23623114840) (lf 23623114840)) (node (lf 3195173) (lf 7231862344203410636812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3375457) (lf 990888684977258516) (lf 335889)) (node (lf 12416524455) (lf 963865983540641820) (lf 122060556337232) (lf 12416524455)) (node (lf 13758980291) (lf 954858786567913518) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 1022398488803180558) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 117656804573212) (lf 1153024869035114522) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 125351037190172) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 9371981916323250487348) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 15235530912) (lf 2023603) (lf 2023603))) (node (node (lf 963857191877664902) (lf 1144009971924451374) (lf 120959567921222) (lf 963857191877664902)) (node (lf 12819341483) (lf 927828390697353246) (lf 12819341483) (lf 12819341483)) (node (lf 9076798002144061571270) (lf 954875279510765644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061708850118846) (lf 1044938474623098940) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 122608365592719) (lf 8926494810) (lf 8560136023695180660784) (lf 122608365592719)) (node (lf 55531042086981) (lf 954876376337989676) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 1026937271595335764) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408175) (lf 122060555780108) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 936836692953399310) (lf 155659)) (node (lf 12013854883) (lf 1144040758115811430) (lf 1153025970560024632) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 125351037239340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 1144031961553010774) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646761) (lf 3391851) (lf 747685509140365334) (lf 1646761)) (node (lf 33538393350157) (lf 112155286749212) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960662733) (lf 1035923580129165358) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718439) (lf 846758100450377748) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 927828393717252126) (lf 122056932065318) (lf 1204243)) (node (lf 134702591025317) (lf 810734797835304990) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 963886874261880886) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 1022421580158320678) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 8926216246) (lf 1153018272636338212) (lf 1269787)) (node (lf 68723570810925) (lf 86869472444446) (lf 68723570810925) (lf 68723570810925)) (node (lf 103972048137830297584074776) (lf 7896161339924160348238) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178765) (lf 124809469689944) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3457359) (lf 1153024868229808142) (lf 1597579)) (node (lf 1368103) (lf 954849988058529820) (lf 1153025970828460092) (lf 1368103)) (node (lf 5436416071) (lf 810743598760230958) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757367775272) (lf 8322482272) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1153022669743390742) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1026932871938015260) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551566) (lf 918833288352202804) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17248919729) (lf 1022425977131155478) (lf 17248919729) (lf 17248919729))) (node (node (lf 1220629) (lf 8925921324) (lf 936849888300892216) (lf 1220629)) (node (lf 34638307680295) (lf 7895990176750040891422) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 8053801014) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164312) (lf 124809335144496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1279055281468424212) (lf 113258623877198) (lf 7969822193439333613606) (lf 1279055281468424212)) (node (lf 17114325167) (lf 98959670804524) (lf 17114325167) (lf 17114325167)) (node (lf 14832795852) (lf 1144027563506221134) (lf 14832795852) (lf 14832795852)) (node (lf 3162391) (lf 792721504743063564) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3211609) (lf 792721505279934484) (lf 319495)) (node (lf 2751782949) (lf 6040158236) (lf 1153040264614051902) (lf 2751782949)) (node (lf 14564335817) (lf 918829989817319470) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 1022408384273760268) (lf 1958125) (lf 1958125))) (node (node (lf 43433863553039) (lf 8926461959) (lf 972865490777735194) (lf 43433863553039)) (node (lf 3288719405) (lf 1026937269984591900) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 9371909858729212428340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 124805576917028) (lf 974947) (lf 974947))) (node (node (lf 47830836387863) (lf 918829990421299246) (lf 891817190561988670) (lf 47830836387863)) (node (lf 3825639449) (lf 86869472100382) (lf 3825639449) (lf 3825639449)) (node (lf 135804653084887) (lf 139646433427510) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884832141374) (lf 140752723574840) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 122606352326807) (lf 1035945570965700694) (lf 6936804530807277813808) (lf 122606352326807)) (node (lf 13356277955) (lf 125351036895276) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 963886876543598676) (lf 811075) (lf 811075)) (node (lf 3326245) (lf 1153018271025725452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 598057) (lf 3514795) (lf 990893083023835156) (lf 598057)) (node (lf 15637749925) (lf 1035923578652311580) (lf 140752388292696) (lf 15637749925)) (node (lf 927853687049044106) (lf 963865984212058158) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389500973) (lf 1022408384407977998) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 125353251864604) (lf 990910675612794906) (lf 1140973581)) (node (lf 1482805) (lf 139646433181724) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 927853678659469366) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 1022413883442593828) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3825410071) (lf 954862085975212084) (lf 120960239009872) (lf 3825410071)) (node (lf 12684976283) (lf 9371873817837565493278) (lf 12684976283) (lf 12684976283)) (node (lf 9076798002144061472918) (lf 963882478497087564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105598) (lf 124809335259198) (lf 2105598) (lf 2105598))) (node (node (lf 8191210140627843104910) (lf 126452763508832) (lf 1153025970023153712) (lf 8191210140627843104910)) (node (lf 97926681115943860034904068) (lf 963886874261880876) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307497435301) (lf 116556555026516) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424565) (lf 990873291411587086) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 140748226936846) (lf 548883)) (node (lf 55528894308389) (lf 8926494840) (lf 990900782021263416) (lf 55528894308389)) (node (lf 118211393167559) (lf 139646433230892) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394278) (lf 8322285658) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812045835) (lf 3359091) (lf 855771900197453846) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 6040240156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1144009971320455214) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 124809334915092) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 86870479028254) (lf 846773497706807344) (lf 1812127763)) (node (lf 134702859460757) (lf 954849988058644510) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785989) (lf 1035944469373550646) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800679) (lf 1022435873809694758) (lf 8523800679) (lf 8523800679))) (node (node (lf 50029725442067) (lf 8926494774) (lf 990895283120865316) (lf 50029725442067)) (node (lf 1564735) (lf 1026907584781385758) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 954876378753957966) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326221) (lf 127558584336488) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 1153030365788028942) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1026907583170199580) (lf 1153030368875036732) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 954858784151748654) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 125352648048740) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3416479) (lf 1153024868766679062) (lf 42334217805837)) (node (lf 105015105904807) (lf 1144026463994478620) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 927840487338524724) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638077617) (lf 124809469149206) (lf 15638077617) (lf 15638077617))) (node (node (lf 46732801187861) (lf 117656670355500) (lf 1044936279357980728) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 783713204902936606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 126450683084854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496542763149099064) (lf 846777891659677752) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 113258624155726) (lf 999902482509824038) (lf 1302559)) (node (lf 4228358201) (lf 98962086723628) (lf 4228358201) (lf 4228358201)) (node (lf 140202699514015) (lf 113258019946574) (lf 140202699514015) (lf 140202699514015)) (node (lf 3293463) (lf 891800696545394700) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3342681) (lf 891800697082265620) (lf 1368199)) (node (lf 3288670245) (lf 8053424156) (lf 1153030369411907652) (lf 3288670245)) (node (lf 1663051) (lf 927837187193028654) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1022421578413490188) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723237347941498886) (lf 8925839388) (lf 6936768489915630878746) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 117653784674332) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 1144013269855060020) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 103364831240252) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 95666437832750) (lf 140750240350270) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 7822338308443889827870) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415255) (lf 927853679867445324) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953183) (lf 1022425979681292348) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 105014032031895) (lf 117655797940231) (lf 1153022671488221232) (lf 105014032031895)) (node (lf 14161600707) (lf 139646432886828) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1026937269984641108) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 1153022669072302092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3506533) (lf 999902481301864468) (lf 1253511)) (node (lf 1400875) (lf 98959670804508) (lf 140753059430504) (lf 1400875)) (node (lf 12249124497688531386436) (lf 963865986091106350) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 1022421578547707918) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 126452897726492) (lf 792723705108496420) (lf 5435957261)) (node (lf 33538661720085) (lf 8322285596) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916739) (lf 112156629106742) (lf 14295916739) (lf 14295916739)) (node (lf 8121131093) (lf 1022421580024102948) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 1026919677798285319) (lf 120960775880792) (lf 5973155865)) (node (lf 104466222563482) (lf 8412670147600688250910) (lf 104466222563482) (lf 104466222563482)) (node (lf 66526426882133) (lf 112158239834188) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 124809335308356) (lf 3293443) (lf 3293443))) (node (node (lf 88521290481808) (lf 9060712544) (lf 1153040263674527792) (lf 88521290481808)) (node (lf 117111747322053) (lf 116556286296108) (lf 117111747322053) (lf 117111747322053)) (node (lf 8707908163813707907236) (lf 117655797973078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473719) (lf 6936651389728249266190) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 6936768483318561112078) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 139646903238780) (lf 999917876880801848) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 126452159529004) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 126452159529050) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3252619) (lf 120957017702422) (lf 10403029131)) (node (lf 26941189316623) (lf 8053506076) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 98962086740020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040927409) (lf 1022401787874983958) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013707411) (lf 86870345056286) (lf 936845490254381104) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1026907583170314270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007239381) (lf 117653784674358) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798647) (lf 1022418282294476848) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404368996933625331722) (lf 139646432886791) (lf 1153049058962374692) (lf 10404368996933625331722)) (node (lf 4228243487) (lf 1144001175227432990) (lf 4228243487) (lf 4228243487)) (node (lf 1558312547387064346) (lf 8412679181188222074958) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260687) (lf 140753059471464) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3490133) (lf 122060555796494) (lf 303109)) (node (lf 127004935774371) (lf 1144001175226662940) (lf 1153040264479834172) (lf 127004935774371)) (node (lf 7047159881) (lf 1026916379263418414) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1144040757646032998) (lf 893027) (lf 893027))) (node (node (lf 112709673787531) (lf 3539325) (lf 1153035863883120662) (lf 112709673787531)) (node (lf 7010555477762724118670) (lf 113256140750876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945487) (lf 954862083492184116) (lf 122609573945487) (lf 122609573945487)) (node (lf 1071986469257216176) (lf 1022407285701640218) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 99516071190675) (lf 126450682658821) (lf 891816091050360892) (lf 99516071190675)) (node (lf 1515577) (lf 810734800788160542) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 1035953265466703926) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711436586065756268) (lf 1022425979412856888) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636696838159) (lf 1035944471454072916) (lf 999903582021468198) (lf 34636696838159)) (node (lf 1441185969646010416) (lf 98964368425004) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 139652943691934) (lf 9371981930616901648462) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375389) (lf 122056529248268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335879) (lf 3473755) (lf 122056529313812) (lf 335879)) (node (lf 7046832169) (lf 95661135872028) (lf 1153040265150922822) (lf 7046832169)) (node (lf 6107553867) (lf 7896161322331974303790) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 124809334849548) (lf 1859755) (lf 1859755))) (node (node (lf 113810124955787) (lf 98965106622492) (lf 990893083426488346) (lf 113810124955787)) (node (lf 3557187619) (lf 117655797940252) (lf 3557187619) (lf 3557187619)) (node (lf 114912858316945) (lf 1026919679140855860) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007251) (lf 124807858618438) (lf 2007251) (lf 2007251))) (node (node (lf 118208171548823) (lf 95666438078510) (lf 120959433703492) (lf 118208171548823)) (node (lf 101716906541208) (lf 918821193724297246) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804653068487) (lf 954875277631717452) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310388959) (lf 120958896332860) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122608365592731) (lf 8926265434) (lf 7674692308155511570480) (lf 122608365592731)) (node (lf 46734412128323) (lf 112156226453548) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304280644) (lf 1026937269984690260) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 1153024868095590412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3539303) (lf 1153029266679037972) (lf 1253509)) (node (lf 11745452195) (lf 963869282075574300) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301387) (lf 95665833852974) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 124809469083662) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 139647037456412) (lf 882795697656070180) (lf 11879456911)) (node (lf 101716973740197) (lf 1144039658134208540) (lf 101716973740197) (lf 101716973740197)) (node (lf 963886882651390098) (lf 1144026463994478646) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8389566517) (lf 124809335046180) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 98965107179572) (lf 14899970208) (lf 14563877015)) (node (lf 1548349) (lf 963857188119035934) (lf 1548349) (lf 1548349)) (node (lf 53332287332425) (lf 112158508318796) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 124809335324742) (lf 3547567) (lf 3547567))) (node (node (lf 10805772432) (lf 125353252061284) (lf 1153049059767681072) (lf 10805772432)) (node (lf 8412634141899923931268) (lf 1026938369496236076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 117655798022230) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 720660612304289806) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 846764700405825550) (lf 155653)) (node (lf 11476967587) (lf 126452763689062) (lf 1153024871048380472) (lf 11476967587)) (node (lf 47834058006599) (lf 125351037190188) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 1035945570361720918) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646737) (lf 3309929) (lf 720660612841160726) (lf 1646737)) (node (lf 24741897609229) (lf 98964099989532) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1026916380605972526) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089199) (lf 124805308383252) (lf 2089199) (lf 2089199))) (node (node (lf 11879587985) (lf 86870478733342) (lf 855775199403425830) (lf 11879587985)) (node (lf 103916265447573) (lf 139646433427484) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 113257751363638) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 1022418281623388198) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 112159112134710) (lf 6789149506826970382372) (lf 14563942553)) (node (lf 8389107757) (lf 86869740830750) (lf 8389107757) (lf 8389107757)) (node (lf 66526963769369) (lf 112158508515404) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 124809469624400) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3440973) (lf 999900281875922958) (lf 1597575)) (node (lf 8412526037914533249156) (lf 86865042718748) (lf 140752388030520) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 7896017207143898185774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 125352647884896) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 3473785) (lf 6936768487716607623190) (lf 13624270987)) (node (lf 97318524510375) (lf 963882476215304220) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 918833286070501428) (lf 1695823) (lf 1695823)) (node (lf 15906709713) (lf 1022418280549646358) (lf 15906709713) (lf 15906709713))) (node (node (lf 12013756563) (lf 1144001175831429150) (lf 846777895753318456) (lf 12013756563)) (node (lf 34638441930791) (lf 6641611579735509680158) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 1144031961552699446) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654554501334) (lf 1022425978875985968) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 33537051025429) (lf 1026932874152804428) (lf 1153018272770555942) (lf 33537051025429)) (node (lf 69823216607263) (lf 95665565057068) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810644) (lf 113256140849230) (lf 1810644) (lf 1810644)) (node (lf 3277077) (lf 6051198665889813790732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3490135) (lf 720660612706942996) (lf 1613957)) (node (lf 1035923583082487942) (lf 113254932512796) (lf 999907981678657598) (lf 1035923583082487942)) (node (lf 14027399365) (lf 7896125293534955274286) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1022401787203895308) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3473791) (lf 828750302701617178) (lf 1171471)) (node (lf 8781505959233624260750) (lf 963886874261880860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491791) (lf 963869282746941492) (lf 131406606491791) (lf 131406606491791)) (node (lf 958563) (lf 1022421579353014298) (lf 958563) (lf 958563))) (node (node (lf 954862087049461892) (lf 810743599364210734) (lf 1044938478381236284) (lf 954862087049461892)) (node (lf 3825655833) (lf 963857187447685150) (lf 3825655833) (lf 3825655833)) (node (lf 122610110882003) (lf 126452159529014) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 120958628094008) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326811) (lf 117656670388310) (lf 122060555993126) (lf 122606352326811)) (node (lf 1597507) (lf 117653515976748) (lf 1597507) (lf 1597507)) (node (lf 23623114832) (lf 963886874932985940) (lf 23623114832) (lf 23623114832)) (node (lf 3227941) (lf 1153011673955860492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3408225) (lf 1153018271562596372) (lf 598033)) (node (lf 15637749927) (lf 95663551791132) (lf 140752388227152) (lf 15637749927)) (node (lf 13758980235) (lf 954858786836348974) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 1022399588314824718) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581174406) (lf 8926216220) (lf 990896381961420826) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 126450683035676) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 98964368982068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 127558583844968) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 98964972421172) (lf 122059079548998) (lf 963857191810515078)) (node (lf 12819341467) (lf 927828391100006430) (lf 12819341467) (lf 12819341467)) (node (lf 8191327264458147414166) (lf 9371900864724097204300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153061708849987774) (lf 140750105632828) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7010483411371519295630) (lf 9060712538) (lf 1153024870511509552) (lf 7010483411371519295630)) (node (lf 97926090784102505085681668) (lf 963883575726948396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 9371972926716181774420) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457327) (lf 140752253452300) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 972865489972428814) (lf 286731)) (node (lf 8338730055520019054755) (lf 1144040757645852679) (lf 990899682509619256) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 126450683084844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 125351037239386) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767374980) (lf 3457387) (lf 792721505414152214) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 113254932594716) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 9371981913024715604014) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 1022421578950361108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 954849991347306526) (lf 1044926383753330726) (lf 1543675923)) (node (lf 134702591025301) (lf 86865042833438) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237843) (lf 116554273030198) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147495) (lf 1022424878693253158) (lf 8121147495) (lf 8121147495))) (node (node (lf 17044376608787) (lf 8926265398) (lf 7231952429390097743908) (lf 17044376608787)) (node (lf 68723570810909) (lf 86869740879902) (lf 68723570810909) (lf 68723570810909)) (node (lf 119311374647496) (lf 954876376740692046) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195149) (lf 1044959922616074328) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3178833) (lf 990896381156114446) (lf 1335443)) (node (lf 30239724216359) (lf 963857187447488540) (lf 8560172059089269456956) (lf 30239724216359)) (node (lf 5973286983) (lf 9371756733043346669614) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757233557544) (lf 139646433427552) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1155085) (lf 3219847) (lf 7010609507207108591638) (lf 1155085)) (node (lf 97318524477583) (lf 1035940071326973980) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920480632667160590) (lf 9371864822732938641460) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906513073) (lf 1022431474689376278) (lf 15906513073) (lf 15906513073))) (node (node (lf 29139004465171) (lf 112159112134700) (lf 972878685319921720) (lf 29139004465171)) (node (lf 34638307680279) (lf 783713202621235230) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406084) (lf 8322236470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164280) (lf 124809469362224) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1279055281468424204) (lf 113258623926350) (lf 8560118003799113007142) (lf 1279055281468424204)) (node (lf 17114325151) (lf 918833285130780716) (lf 17114325151) (lf 17114325151)) (node (lf 140202699579599) (lf 1026933971449806926) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 828750301762093068) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3227993) (lf 828750302298963988) (lf 581639)) (node (lf 3288670247) (lf 6442811420) (lf 122060556189758) (lf 3288670247)) (node (lf 15638077641) (lf 9371864819434403758126) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 1022413881831981068) (lf 1941731) (lf 1941731))) (node (node (lf 43433863667727) (lf 86863432089605) (lf 120957017735194) (lf 43433863667727)) (node (lf 3288702993) (lf 116556286296092) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 98962489688116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 124805711134758) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 927837189676056622) (lf 972881983854805054) (lf 47832447049751)) (node (lf 8120639541) (lf 86869740535838) (lf 8120639541) (lf 8120639541)) (node (lf 122610110881943) (lf 139646433460278) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832075838) (lf 855787289937690684) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 105014166282383) (lf 1035945571099918422) (lf 7231952435987167510576) (lf 105014166282383)) (node (lf 13624713411) (lf 126450682740780) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 963886876812034132) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 6936804511016068513804) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 1153022669609173012) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 95665565057052) (lf 127558248792168) (lf 12416589993)) (node (lf 1679437) (lf 8412679163596036030510) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1022413881966198798) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 125351036682247) (lf 122060555894810) (lf 3288473615)) (node (lf 33538930286629) (lf 125351037239324) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 954875276826345526) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1022418281489170468) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 963869285229969460) (lf 122059750637648) (lf 5972893719)) (node (lf 12819259563) (lf 7896161313535881281566) (lf 12819259563) (lf 12819259563)) (node (lf 9076798001593970114710) (lf 963882478765523020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1044959920871243838) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 8926462048) (lf 1153029268558086192) (lf 8191210140627843072142)) (node (lf 117111747289283) (lf 116554273030188) (lf 117111747289283) (lf 117111747289283)) (node (lf 134705543946405) (lf 1144030862041350228) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522869) (lf 1153002877996924942) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 1153011674090078222) (lf 548899)) (node (lf 55528894341157) (lf 8322482183) (lf 1153030368606601272) (lf 55528894341157)) (node (lf 127008023060679) (lf 125352379449388) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 139646433230938) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2885787659) (lf 3391859) (lf 891800697216483350) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 6442893340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 927840484519755828) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 124809469132820) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422773267) (lf 1026907585385365534) (lf 855780696961564720) (lf 3422773267)) (node (lf 134702322458773) (lf 963857187447603230) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 116556286296118) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800663) (lf 124809469280294) (lf 8523800663) (lf 8523800663))) (node (node (lf 50029859659795) (lf 9060712502) (lf 1153024869706203172) (lf 50029859659795)) (node (lf 4228309039) (lf 1035914784036143134) (lf 4228309039) (lf 4228309039)) (node (lf 119311374549144) (lf 954876379022393422) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162383) (lf 17181671523) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1153035863346249742) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1035914782559158300) (lf 1153035866433257532) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 963865983540707374) (lf 7047028805) (lf 7047028805)) (node (lf 15638241449) (lf 1144039658134372452) (lf 15638241449) (lf 15638241449))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 990896381692985366) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 954876376337989660) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945543) (lf 927840487606960180) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248690353) (lf 1044959918186889238) (lf 17248690353) (lf 17248690353))) (node (node (lf 83417800140907063963435012) (lf 117653515894791) (lf 140749837697080) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 9371729702649489375262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 8053850166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 1022420481854636088) (lf 1024123) (lf 1024123))) (node (node (lf 17044242358287) (lf 116557158809684) (lf 8560136018197622521894) (lf 17044242358287)) (node (lf 4228358193) (lf 98962489376812) (lf 4228358193) (lf 4228358193)) (node (lf 139652943757518) (lf 1144027563506270286) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326231) (lf 936836692819181580) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3359067) (lf 936836693356052500) (lf 1630343)) (node (lf 3825541157) (lf 8321859612) (lf 1153040265016705092) (lf 3825541157)) (node (lf 5302231115) (lf 927837188803641390) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1022425976460066828) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723245044590043142) (lf 9060057116) (lf 990888685379911706) (lf 81605370723245044590043142)) (node (lf 97318457376912) (lf 117654187327516) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553310987325458780586000) (lf 98964100350004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 124807187529788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546408279848181766) (lf 95663954444293) (lf 891820489096872004) (lf 84023517546408279848181766)) (node (lf 101716906541208) (lf 918821191442595870) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976631495) (lf 927853681746493516) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358953151) (lf 936852083230507068) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 122606218076311) (lf 117656670666838) (lf 7010609521500759752752) (lf 122606218076311)) (node (lf 14161633475) (lf 927853678659469356) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 116556286345300) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 7010609501709550452748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3359079) (lf 1153024868632461332) (lf 1384583)) (node (lf 3154485291) (lf 918833285130780700) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 9371909855430677545006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 1022425976594284558) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 8926461980) (lf 828752502127525924) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 139646433230876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1026932871938015286) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 1022425978070679588) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1035926879268028468) (lf 122060287508568) (lf 10268893333)) (node (lf 104466222497946) (lf 954849990474891294) (lf 104466222497946) (lf 104466222497946)) (node (lf 53332287348809) (lf 112158508269644) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 124809469526084) (lf 3326211) (lf 3326211))) (node (node (lf 10805821592) (lf 1035953267547095140) (lf 122060556075056) (lf 10805821592)) (node (lf 125907840344261) (lf 1144030862041055276) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 1144031961552732246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 7969669057857863204878) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7674638246268285353998) (lf 1335429)) (node (lf 125906229436579) (lf 139647037456508) (lf 8560262128882793775160) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 1144040757645852716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1144040757645852762) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3375481) (lf 122056529330198) (lf 11476770955)) (node (lf 34637904994319) (lf 8321941532) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 98962489393204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936145) (lf 124805308399638) (lf 17248936145) (lf 17248936145))) (node (node (lf 14161191059) (lf 86870479274014) (lf 972874287273410608) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1035914782559272990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 117654187327542) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 846773493613166640) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671579283) (lf 139647037456438) (lf 6789194543922755797030) (lf 10671579283)) (node (lf 8523341871) (lf 954858784151683116) (lf 8523341871) (lf 8523341871)) (node (lf 1558312547386998810) (lf 8486466157483194499150) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326223) (lf 720654015100207116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 565253) (lf 3359063) (lf 140752253468686) (lf 565253)) (node (lf 127005338427555) (lf 95660598984732) (lf 122060556173372) (lf 127005338427555)) (node (lf 13490512069) (lf 95665565122606) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 139646433460344) (lf 893003) (lf 893003))) (node (node (lf 79174300680324) (lf 3359103) (lf 999917874599100438) (lf 79174300680324)) (node (lf 8781505959783715651750) (lf 1026933971449659420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 8412670159695316156468) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153052362329948336) (lf 1022408385213284378) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 117110136283283) (lf 126452763508780) (lf 936852087324147772) (lf 117110136283283)) (node (lf 3825655861) (lf 810734802398773278) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 125352379449398) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 1022431476971077688) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1288063580368977934) (lf 116557159006292) (lf 1153025969352065062) (lf 1288063580368977934)) (node (lf 175926021685304) (lf 1144013269854748716) (lf 175926021685304) (lf 175926021685304)) (node (lf 1144036915261587614) (lf 113258020143182) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3490077) (lf 1044923083876270092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598023) (lf 3490139) (lf 1044923084413141012) (lf 598023)) (node (lf 7046897705) (lf 918829986595848220) (lf 122060556255302) (lf 7046897705)) (node (lf 6107521091) (lf 954858784554647598) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 124809469067276) (lf 1663147) (lf 1663147))) (node (node (lf 113811198828687) (lf 8925921308) (lf 1153022670011826202) (lf 113811198828687)) (node (lf 3557187603) (lf 117656066375708) (lf 3557187603) (lf 3557187603)) (node (lf 14027448521) (lf 9371972909123995729972) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 124808529707088) (lf 2007219) (lf 2007219))) (node (node (lf 711652314142883974) (lf 95666438111278) (lf 140750643003460) (lf 711652314142883974)) (node (lf 12416516248) (lf 9371864810638310735902) (lf 12416516248) (lf 12416516248)) (node (lf 122609976533143) (lf 8412670172889455689804) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310257855) (lf 124809335242812) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 105014031999119) (lf 9060483162) (lf 7969840213335401267248) (lf 105014031999119)) (node (lf 55531042021443) (lf 112156629106732) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 116556554829908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 990896381021896716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384581) (lf 3178857) (lf 990910675210141716) (lf 1384581)) (node (lf 1433771) (lf 98962086723612) (lf 1433771) (lf 1433771)) (node (lf 114912724082829) (lf 1144009971320176686) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 1044959917650018318) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 86870344433694) (lf 972867690203643940) (lf 14026940559)) (node (lf 101716973740181) (lf 126451891093532) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 963883575726948406) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 124809469263908) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 98964368424965) (lf 127558114082920) (lf 10805780629)) (node (lf 4094074925) (lf 963857189729648670) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769429) (lf 1144026463994642508) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 124809469542470) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1144039658604183652) (lf 7010609525898806263864) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1035945568885194796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 117656066457686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 990876589946519566) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 855771899660582926) (lf 90119)) (node (lf 12013838499) (lf 126452897906790) (lf 990896383974686776) (lf 12013838499)) (node (lf 56630687948871) (lf 8053801004) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 117656066654294) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1384601) (lf 3342697) (lf 990876590483390486) (lf 1384601)) (node (lf 33538393350181) (lf 98964368424988) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 1026916380874407982) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958095) (lf 1022407285298987028) (lf 1958095) (lf 1958095))) (node (node (lf 14027071633) (lf 918821194462494750) (lf 972868789715271718) (lf 14027071633)) (node (lf 134702859493557) (lf 139646433460252) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308436063486623812) (lf 113258019799094) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 846767996055027750) (lf 16443416757) (lf 16443416757))) (node (node (lf 14564139161) (lf 113258623778870) (lf 6789194542823244169252) (lf 14564139161)) (node (lf 8389107741) (lf 1026907583170740254) (lf 8389107741) (lf 8389107741)) (node (lf 103971162662587912732344344) (lf 1144026463994839116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293449) (lf 1044959922079203408) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1153022669206519822) (lf 1204363)) (node (lf 1026919682161262724) (lf 918821190502694940) (lf 990896384243122236) (lf 1026919682161262724)) (node (lf 1646665) (lf 810743596478529582) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1144039658134208608) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 3506553) (lf 1153018271696814102) (lf 11476885643)) (node (lf 105015240155307) (lf 112156226453532) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 918833286473154612) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906709681) (lf 846759199962005526) (lf 15906709681) (lf 15906709681))) (node (node (lf 14161240211) (lf 95666437472300) (lf 855785095008075832) (lf 14161240211)) (node (lf 34638441930775) (lf 783713200205316126) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 6443188278) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295513) (lf 1022431476434206768) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537051025421) (lf 112159112495180) (lf 6936804525309719674918) (lf 33537051025421)) (node (lf 11732696719070564040734) (lf 95665833492524) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810636) (lf 113257751461966) (lf 1810636) (lf 1810636)) (node (lf 3293461) (lf 7231790286609372577804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122887) (lf 3539287) (lf 738678309751390228) (lf 122887)) (node (lf 1035923583015338118) (lf 116553870049308) (lf 990910678028714046) (lf 1035923583015338118)) (node (lf 14564270277) (lf 918829987938271278) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 124805308317708) (lf 614443) (lf 614443))) (node (node (lf 25840603766799) (lf 3506559) (lf 846764701211131930) (lf 25840603766799)) (node (lf 1450033) (lf 116554273030172) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 963869284357554228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 124809334964250) (lf 958547) (lf 958547))) (node (node (lf 954862087250813060) (lf 95666437537838) (lf 140750106132540) (lf 954862087250813060)) (node (lf 8120639543) (lf 86867861487646) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 1144040757645852726) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832141422) (lf 122058139525176) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88521357582479) (lf 117656670437462) (lf 140752253665318) (lf 88521357582479)) (node (lf 4765294659) (lf 6040240172) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 8412679184486756958292) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 6936768482219049484300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3440993) (lf 6936804515414115024916) (lf 335897)) (node (lf 11879653541) (lf 95663954444316) (lf 122060556402776) (lf 11879653541)) (node (lf 13893198019) (lf 9371900848231422787630) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 1022401787338113038) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574514024582) (lf 9060433948) (lf 1153025968546758682) (lf 7600842271574514024582)) (node (lf 1466531) (lf 8053800988) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 1144013269855305780) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 17181728928) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 918833288956182580) (lf 140750777221190) (lf 1253401)) (node (lf 12685041835) (lf 927828392710619166) (lf 12685041835) (lf 12685041835)) (node (lf 9076798002144061571222) (lf 963882476483821644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153061708313116862) (lf 140752723607612) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8191075032088930599054) (lf 125353251864672) (lf 7969849220534656024624) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 1026933971449659436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 1035944470850093140) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522863) (lf 140752387670028) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 120957017636878) (lf 548875)) (node (lf 1351717) (lf 1144040758250029158) (lf 1153029269094957112) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8053850156) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 126450683084890) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 3285391) (lf 828750302433181718) (lf 1138699)) (node (lf 59926403915789) (lf 116553870131228) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 95665834098734) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 1022425976996937748) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 963857190736281630) (lf 140748629737510) (lf 1812111379)) (node (lf 103915996881045) (lf 918821190502809630) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 116554675683382) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 1022425978204897318) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044376608779) (lf 125353251864630) (lf 7969822192339821985828) (lf 17044376608779)) (node (lf 68723570745373) (lf 1144001175227203614) (lf 68723570745373) (lf 68723570745373)) (node (lf 977398781112287384) (lf 954876377143345230) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 140752723837016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3211601) (lf 1153025967741452302) (lf 1597587)) (node (lf 56628540203047) (lf 86867458637852) (lf 1153029269363392572) (lf 56628540203047)) (node (lf 7047028807) (lf 918829986595913774) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 139646433460320) (lf 15638257893) (lf 15638257893))) (node (node (lf 24740957921293) (lf 3375485) (lf 990895282181341206) (lf 24740957921293)) (node (lf 105015240155279) (lf 112158239719452) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300615) (lf 927840485325258804) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248886993) (lf 1022435872735952918) (lf 17248886993) (lf 17248886993))) (node (node (lf 29139004497941) (lf 113258623778860) (lf 120958628397112) (lf 29139004497941)) (node (lf 30239992635415) (lf 783713203023888414) (lf 30239992635415) (lf 30239992635415)) (node (lf 8117540287063797563540) (lf 139646433181750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872496543863466033208) (lf 1044959919931719728) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478020865789331144716) (lf 1026933973664432206) (lf 1153022670817132582) (lf 10478020865789331144716)) (node (lf 140200551768223) (lf 927840484519739436) (lf 140200551768223) (lf 140200551768223)) (node (lf 122609976598687) (lf 1035941170838765646) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227927) (lf 846764700271607820) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1171591) (lf 3277145) (lf 846764700808478740) (lf 1171591)) (node (lf 3825541159) (lf 125351036813340) (lf 140752253861950) (lf 3825541159)) (node (lf 15638143177) (lf 7822347324439237607470) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 1022418279878557708) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 86863432089607) (lf 122056529362970) (lf 81604190059559036492267526)) (node (lf 11215841098488869093392) (lf 116556554731548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 98964100300852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 124806382223408) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 954858787440328750) (lf 120959031050302) (lf 84022336846697872777953286)) (node (lf 8120639529) (lf 1144001175226859550) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 7822347340931912024140) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529086) (lf 882808887701962812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122606352326799) (lf 117655797940229) (lf 999900284157624368) (lf 122606352326799)) (node (lf 14161584323) (lf 8053506092) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 9371909876321398472788) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1106053) (lf 3424613) (lf 7010609506107596963860) (lf 1106053)) (node (lf 15637815465) (lf 95665833492508) (lf 17181688028) (lf 15637815465)) (node (lf 42336231399437) (lf 8486466139891008454702) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 1022418280012775438) (lf 1941733) (lf 1941733))) (node (node (lf 5435957263) (lf 125353386082332) (lf 140752253567002) (lf 5435957263)) (node (lf 33538930286613) (lf 126450683084828) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 963882476215304246) (lf 6107586627) (lf 6107586627)) (node (lf 8389599349) (lf 846766896543399972) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410069) (lf 98964972716084) (lf 1044949473497514064) (lf 3825410069)) (node (lf 12819194011) (lf 954849988461625374) (lf 12819194011) (lf 12819194011)) (node (lf 1777753) (lf 9371909871923351961676) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 140752723623998) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 8053850119) (lf 1153030368069730352) (lf 8191210140077751713934)) (node (lf 125907840311491) (lf 116554675683372) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 1144030862041382996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 720658413281001486) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 990883187016384526) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 9060712568) (lf 1153035866164822072) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 125352647884844) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076843046387410583718) (lf 125352379449434) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3424627) (lf 936836693490270230) (lf 1812062219)) (node (lf 1433647) (lf 125351036895260) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 954862082686631988) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248936169) (lf 1044959918052671508) (lf 17248936169) (lf 17248936169))) (node (node (lf 10134659219) (lf 1026907585519583262) (lf 882802294725836848) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 86867458752542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 116556554731574) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1044959919260631078) (lf 8523800631) (lf 8523800631))) (node (node (lf 50029859659787) (lf 139646432886789) (lf 990896382632509476) (lf 50029859659787)) (node (lf 4228309023) (lf 86869741076510) (lf 4228309023) (lf 4228309023)) (node (lf 119311240331416) (lf 9371900865823608832078) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211535) (lf 17181728988) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3391829) (lf 990910674807488526) (lf 106501)) (node (lf 88859811120685952419553286) (lf 86869471903772) (lf 990910677894496316) (lf 88859811120685952419553286)) (node (lf 5973352521) (lf 95663551856686) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 126452159676518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 999903580947726358) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 963883575726948380) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 9371873829932193398836) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153052362330144976) (lf 140752723296278) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 83418980732527781374738436) (lf 8926216236) (lf 855787294031331388) (lf 83418980732527781374738436)) (node (lf 93696104703966975552176150) (lf 810734797969588254) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 8322285622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040507) (lf 1022421581366280248) (lf 1040507) (lf 1040507))) (node (node (lf 34636696870935) (lf 1026937272199315540) (lf 1153024869840420902) (lf 34636696870935)) (node (lf 4228325425) (lf 1026919677798285356) (lf 4228325425) (lf 4228325425)) (node (lf 122609909481630) (lf 1026933972792016974) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162395) (lf 972865489838211084) (lf 3162395) (lf 3162395)))) (node (node (node (lf 139271) (lf 3391835) (lf 972865490375082004) (lf 139271)) (node (lf 7046766629) (lf 139646432804892) (lf 122060556238916) (lf 7046766629)) (node (lf 5167996995) (lf 927837189072076846) (lf 5167996995) (lf 5167996995)) (node (lf 1958059) (lf 1022431474018287628) (lf 1958059) (lf 1958059))) (node (node (lf 113810124972175) (lf 95666437472284) (lf 1153018271965249562) (lf 113810124972175)) (node (lf 1466419) (lf 1026938369496236060) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 98964368785460) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 124807321747518) (lf 2023669) (lf 2023669))) (node (node (lf 87421443301523) (lf 95663954444295) (lf 936856485370658884) (lf 87421443301523)) (node (lf 12416614568) (lf 918821191845249054) (lf 12416614568) (lf 12416614568)) (node (lf 122609976631447) (lf 7896161338824648720460) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358887647) (lf 972880880249536572) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014032031887) (lf 117656804884566) (lf 7231970450385677025328) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 954875276826345516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 116556554780756) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 990895281510252556) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646727) (lf 3424615) (lf 990896381558767636) (lf 1646727)) (node (lf 3020251171) (lf 927840484519739420) (lf 3020251171) (lf 3020251171)) (node (lf 12249124496039062568972) (lf 95663954804782) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1022431474152505358) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 9060679708) (lf 846766900637040676) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 125352379449372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 112158239719478) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 1022431475628900388) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 98964972961844) (lf 1044953871544025176) (lf 10805780631)) (node (lf 103366039781530) (lf 954849990743326750) (lf 103366039781530) (lf 103366039781530)) (node (lf 66526963769431) (lf 1026932871938179148) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 140752723673156) (lf 3416479) (lf 3416479))) (node (node (lf 10805821584) (lf 125353252028516) (lf 140752253747248) (lf 10805821584)) (node (lf 125908377247941) (lf 117653784674348) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1026938369496318038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309881) (lf 990874390923231246) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 990888684574605326) (lf 1597573)) (node (lf 125906229469349) (lf 86864371630108) (lf 1153040264211398712) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 8322482220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 8322482266) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 3408249) (lf 140748227002390) (lf 13624254603)) (node (lf 34637770711055) (lf 139646432886812) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 98964100005940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936113) (lf 1022407285433204758) (lf 17248936113) (lf 17248936113))) (node (node (lf 10403111059) (lf 86870345089054) (lf 120958091526192) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 86869472018462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1035945568885194806) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 1022420481317765168) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 927853682350473292) (lf 6936768496512700645414) (lf 10671579275)) (node (lf 8523341855) (lf 963865983540641836) (lf 8523341855) (lf 8523341855)) (node (lf 12765696388194831515674) (lf 963883578008715342) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 990869992742436876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3408215) (lf 140752387686414) (lf 1155205)) (node (lf 783718705347707014) (lf 98959536521244) (lf 140752253845564) (lf 783718705347707014)) (node (lf 14027399367) (lf 95665833558062) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 1022395190134030348) (lf 909411) (lf 909411))) (node (node (lf 918813498284261508) (lf 3383707) (lf 122060555862038) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1035941170838618140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 954862085102796852) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153052362061512880) (lf 1022413882771505178) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 117110136316053) (lf 8926461996) (lf 972880884343177276) (lf 117110136316053)) (node (lf 31339772813353) (lf 810734802667208734) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419557713788998) (lf 125352647884854) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065756220) (lf 1022435875017654328) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88521357615255) (lf 116556286296071) (lf 1153035864956862502) (lf 88521357615255)) (node (lf 175926021685296) (lf 112155286749228) (lf 175926021685296) (lf 175926021685296)) (node (lf 193520556769360) (lf 1144027563506466894) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522847) (lf 140748226920460) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204805) (lf 3539291) (lf 140748226986004) (lf 204805)) (node (lf 11342766245) (lf 927837185984806940) (lf 140752253927494) (lf 11342766245)) (node (lf 6107521035) (lf 954858784957300782) (lf 6107521035) (lf 6107521035)) (node (lf 1071986468854513834) (lf 1044959917515800588) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 6420178585566483398790) (lf 112159246352412) (lf 7010609509406131847194) (lf 6420178585566483398790)) (node (lf 3691405347) (lf 1144031961552699420) (lf 3691405347) (lf 3691405347)) (node (lf 14027448465) (lf 1035926878395613236) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 124809066578008) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 95666572329006) (lf 936857584882286662) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 7822347315643144585246) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804653068439) (lf 8486457149184428113996) (lf 135804653068439) (lf 135804653068439)) (node (lf 140203773386943) (lf 122058407960636) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218043535) (lf 125353251864666) (lf 990895283926171696) (lf 122606218043535)) (node (lf 46734412161093) (lf 112158239719468) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 1144030862041153620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 1153025967607234572) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3211625) (lf 122060555845652) (lf 1646725)) (node (lf 11745452171) (lf 98962489376796) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849541) (lf 95665565466670) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 140752723230734) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 86870478651422) (lf 120957286219812) (lf 10805715085)) (node (lf 103915996995733) (lf 126452159528988) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369477) (lf 113255738097718) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564533) (lf 1044959919126413348) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 98964972994612) (lf 17181671584) (lf 12416393365)) (node (lf 4094074909) (lf 963857189998084126) (lf 4094074909) (lf 4094074909)) (node (lf 53332287332377) (lf 1026932873280389196) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 1044959921408114758) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1144039658738401380) (lf 7231970454783723536440) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 117655797940268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 1144031961552781398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 747685508603494414) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548871) (lf 3424579) (lf 891800696679612430) (lf 548871)) (node (lf 11476983971) (lf 1144040757645852677) (lf 999903583229427768) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8322236460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 1144031961552978006) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1646745) (lf 3359083) (lf 738678309885607958) (lf 1646745)) (node (lf 26941055082509) (lf 1144013269854748700) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9371972905825460846638) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 1022413882368851988) (lf 1958063) (lf 1958063))) (node (node (lf 14027202705) (lf 927828393583034398) (lf 120957420437542) (lf 14027202705)) (node (lf 101716973625493) (lf 783713199668428830) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623764) (lf 1144027563506122806) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 1022420480646676518) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 116557158711350) (lf 6936768495413189017636) (lf 7969822190145161576596)) (node (lf 33538661785629) (lf 1035914782559698974) (lf 33538661785629) (lf 33538661785629)) (node (lf 103972048106303450790821912) (lf 1144026463994871884) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326217) (lf 124809335472216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3440975) (lf 999902480899211278) (lf 1335435)) (node (lf 1026919682362613892) (lf 927828389891653660) (lf 999903583497863228) (lf 1026919682362613892)) (node (lf 4899528773) (lf 810743598491795502) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 126452159529056) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624369291) (lf 3539321) (lf 6936804516513626652694) (lf 13624369291)) (node (lf 97318524510351) (lf 112156629106716) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551622) (lf 918833288083767348) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17248919761) (lf 1022420479572934678) (lf 17248919761) (lf 17248919761))) (node (node (lf 7748434236364146507923) (lf 98964972404780) (lf 882806692772347960) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 7822203200455068467230) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206549) (lf 126450683035702) (lf 134705007206549) (lf 134705007206549)) (node (lf 66527500640313) (lf 1022435874480783408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537050976269) (lf 963883578881130574) (lf 7231952430489609371686) (lf 33537050976269)) (node (lf 12819226783) (lf 1144009971319816236) (lf 12819226783) (lf 12819226783)) (node (lf 14832795852) (lf 113258019897422) (lf 14832795852) (lf 14832795852)) (node (lf 3326229) (lf 720660612170072076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3178841) (lf 747685509006147604) (lf 188423)) (node (lf 1384489) (lf 117653515894812) (lf 999917877283455038) (lf 1384489)) (node (lf 15638012101) (lf 918829989548884014) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 1022407284762116108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43432789811215) (lf 3539327) (lf 855771900465889306) (lf 43432789811215)) (node (lf 26941189365801) (lf 116554675683356) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781587041621250719886) (lf 963869284625989684) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 1044959918455324698) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 95666571755566) (lf 882809991307231294) (lf 1237015)) (node (lf 3825639465) (lf 1026907583170396190) (lf 3825639465) (lf 3825639465)) (node (lf 122610110881991) (lf 8322482230) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529086) (lf 1044959920468590648) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282391) (lf 1026938371710943318) (lf 140752387883046) (lf 105014166282391)) (node (lf 97322144410151951708749891) (lf 6442893356) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 843875) (lf 8486466160781729382484) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 990888684440387596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3490145) (lf 7231952420594004721684) (lf 598041)) (node (lf 12416524453) (lf 1026916379263352860) (lf 140752254074968) (lf 12416524453)) (node (lf 13893197963) (lf 963865983809404974) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 124805308334094) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 9060483100) (lf 1153035864151556122) (lf 1187857)) (node (lf 1466515) (lf 8322236444) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 1144013269855338548) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1022408385884373028) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 927840488210939956) (lf 972891879459455056) (lf 1677910037)) (node (lf 12685041819) (lf 927828392979054622) (lf 12685041819) (lf 12685041819)) (node (lf 9076770979996205891734) (lf 963882476886474828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148553160883421374) (lf 1022425979815510078) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104918) (lf 125353386082400) (lf 990896383437815856) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 113257751363628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 9371981933915436531796) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 720657313769357326) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 122056529264654) (lf 286739)) (node (lf 55528357437477) (lf 8322482181) (lf 7969885253729721565240) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 8322285612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 8053850202) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1006739467) (lf 3482023) (lf 846764700942696470) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 117653515976732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 1144009971320422446) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718415) (lf 1022431474555158548) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 86870344810526) (lf 828759099197292592) (lf 3422724115)) (node (lf 134702859460773) (lf 927828389891768350) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530389) (lf 1026937269984591926) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 1022431475763118118) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 8926462006) (lf 1153022670682914852) (lf 50029859676187)) (node (lf 1548468) (lf 1026907584512950302) (lf 1548468) (lf 1548468)) (node (lf 119311374647448) (lf 8412670173988967317582) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260685) (lf 15235530972) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3244369) (lf 1153029266276384782) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 86867861291036) (lf 990900782289698876) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 927837185984872494) (lf 5436416069) (lf 5436416069)) (node (lf 15638257833) (lf 9371981942711529554020) (lf 15638257833) (lf 15638257833))) (node (node (lf 42333143965709) (lf 3391869) (lf 999902481436082198) (lf 42333143965709)) (node (lf 131403519221903) (lf 112158508154908) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945547) (lf 927840485727911988) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248886961) (lf 124809334931478) (lf 17248886961) (lf 17248886961))) (node (node (lf 46731190542357) (lf 116557158711340) (lf 122058140024888) (lf 46731190542357)) (node (lf 34638307581975) (lf 783713204634501150) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 125351037239350) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543862660726840) (lf 140752723509296) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1279055281468375052) (lf 113258624122958) (lf 7010609516003201613862) (lf 1279055281468375052)) (node (lf 139650795946142) (lf 963869282075574316) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202699579551) (lf 113257751511118) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 855771899526365196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3293529) (lf 855771900063236116) (lf 1237127)) (node (lf 7046766631) (lf 126450682658844) (lf 140752388079678) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 7896134300734210031662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941675) (lf 846753702403866636) (lf 1941675) (lf 1941675))) (node (node (lf 81605370651179753903570950) (lf 86870478536732) (lf 140748227035162) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 1144030862041055260) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 98964368736308) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 124806919094328) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 963865983540641799) (lf 122058542678078) (lf 84023517438318590189256710)) (node (lf 8120639513) (lf 7600977379558972555294) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 7896134317226884448332) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953199) (lf 891816086956720188) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122608365609119) (lf 117656670634070) (lf 8560118009296671146032) (lf 122608365609119)) (node (lf 13624729795) (lf 8321941548) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 116554675732564) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 990893082486964236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3457381) (lf 990895282047123476) (lf 1187975)) (node (lf 15637881001) (lf 1144009971319816220) (lf 140753059414120) (lf 15637881001)) (node (lf 44535388872717) (lf 963865985822670894) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 846754801915494414) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 126450682527749) (lf 140752387784730) (lf 3288473613)) (node (lf 31339638464533) (lf 8053850140) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 112156226453558) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 1022420480512458788) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 140751448309840) (lf 5972893717)) (node (lf 104466222563498) (lf 954849988864278558) (lf 104466222563498) (lf 104466222563498)) (node (lf 53332287348821) (lf 112156629221452) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 1022425980218163268) (lf 3260675) (lf 3260675))) (node (node (lf 88521290481808) (lf 8926494816) (lf 1153035865627951152) (lf 88521290481808)) (node (lf 125908377182403) (lf 1026937269984591916) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229092) (lf 117654187360342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 6124994650483552600078) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1153012773601722382) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 139646903238776) (lf 990910677626060856) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1144039658134208556) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 125352647884890) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3506547) (lf 972865490509299734) (lf 9597722763)) (node (lf 34637904994343) (lf 126450682740764) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 963869282075590708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927441) (lf 140752723279892) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403094675) (lf 1035914784774340638) (lf 891809493980594224) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 86867861405726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237829) (lf 1144030862041055286) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 140752723427366) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404098780955983101962) (lf 139646903238710) (lf 122060555976740) (lf 10404098780955983101962)) (node (lf 8523341879) (lf 1144001175227400222) (lf 8523341879) (lf 8523341879)) (node (lf 1558312547387064394) (lf 963883576398102606) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244303) (lf 17181728990) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3424597) (lf 1153040261392826382) (lf 172037)) (node (lf 96218610196643) (lf 86869740339228) (lf 999917877149237308) (lf 96218610196643)) (node (lf 7047094345) (lf 95663954509870) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 1144040757646000230) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 1153025968278323222) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 113255738097692) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 7896161325630509187124) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153052362330144944) (lf 124805308432410) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 83418980840614172431630340) (lf 125353251864620) (lf 882808891795603516) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 7600869293167915466782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 139646433230902) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 1022424879901212728) (lf 1007707) (lf 1007707))) (node (node (lf 34636696870927) (lf 1026937269984591879) (lf 990896382766727206) (lf 34636696870927)) (node (lf 4094107697) (lf 98964099989548) (lf 4094107697) (lf 4094107697)) (node (lf 139652943757470) (lf 1035941172046774350) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277083) (lf 120957017620492) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204807) (lf 3440987) (lf 120957017686036) (lf 204807)) (node (lf 3825606697) (lf 810743593928343580) (lf 999917877820325958) (lf 3825606697)) (node (lf 6107537483) (lf 9371873826633658515502) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1022435872064864268) (lf 1859787) (lf 1859787))) (node (node (lf 113811198713999) (lf 98964972404764) (lf 6936804518712649908250) (lf 113811198713999)) (node (lf 3691421747) (lf 1035945568885194780) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 1144013269855109172) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 124807724400708) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 1026916381478387758) (lf 972885282389688388) (lf 118207768879251)) (node (lf 12416614552) (lf 918821193455861790) (lf 12416614552) (lf 12416614552)) (node (lf 118211661586583) (lf 954875277229064268) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358756543) (lf 1022435875286089788) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218076303) (lf 1144031962157006934) (lf 7305757426680649449520) (lf 122606218076303)) (node (lf 1613893) (lf 963882476215304236) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1144030862041104468) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 999902480764993548) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1187973) (lf 3457383) (lf 1153025968144105492) (lf 1187973)) (node (lf 10994466657705893576714) (lf 954862082686615580) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 95665565417518) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 124809334865934) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 9060712476) (lf 855774099891798052) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 125352647884828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 112158508154934) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 1022435873675477028) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 98964099989511) (lf 140751985180760) (lf 12416393367)) (node (lf 104465551409306) (lf 9371900839435329765406) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332287348761) (lf 112158239883340) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 1022435875957178438) (lf 3514795) (lf 3514795))) (node (node (lf 88521290481808) (lf 125352379449351) (lf 140752387964976) (lf 88521290481808)) (node (lf 7822338331541218279556) (lf 117654187327532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1035945568885276758) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 1153003977508569102) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1153018271159943182) (lf 1138823)) (node (lf 810740302977712260) (lf 783713199668314140) (lf 122060556140600) (lf 810740302977712260)) (node (lf 8486466154191170060422) (lf 139646433427500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 139646433427546) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403045515) (lf 3424633) (lf 6936723451720333836310) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 927853678659469340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 98964368441396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040730801) (lf 1022408384944848918) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013723795) (lf 86870479306782) (lf 122057603153968) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 86869740453918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 117655797940278) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 1022421580829409328) (lf 17114783959) (lf 17114783959))) (node (node (lf 86871821664394) (lf 954875280114745420) (lf 990888686185218086) (lf 86871821664394)) (node (lf 69823216672815) (lf 95663954444332) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832795852) (lf 963883578277150798) (lf 14832795852) (lf 14832795852)) (node (lf 3195157) (lf 1152999579327774732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3424599) (lf 1153049057485979662) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3624239132) (lf 140752388063292) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1144009971319881774) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1022398488668962828) (lf 909387) (lf 909387))) (node (node (lf 112159649513604) (lf 3408255) (lf 140752253534230) (lf 112159649513604)) (node (lf 8781505959783715651726) (lf 113257751363612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491847) (lf 9371900851529957670964) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153051262549885104) (lf 1022418280818081818) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 810731505810817156) (lf 8926494764) (lf 120958896832572) (lf 810731505810817156)) (node (lf 66524279136309) (lf 927828389891850270) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419557713788950) (lf 1144039658134208566) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065690684) (lf 120958627897400) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88521357615247) (lf 116557159039060) (lf 990910676418101286) (lf 88521357615247)) (node (lf 175926021652528) (lf 113254932594732) (lf 175926021652528) (lf 175926021652528)) (node (lf 193520556769360) (lf 1144027563506499662) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178789) (lf 6936714439023520940044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3318163) (lf 6936768486617095995412) (lf 204817)) (node (lf 11879653543) (lf 954858784151683100) (lf 140752388145222) (lf 11879653543)) (node (lf 13893214411) (lf 8412670156396781273134) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 140752723214348) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 113258757996572) (lf 999902481704517658) (lf 7600770206283894702214)) (node (lf 1482931) (lf 6443188252) (lf 1482931) (lf 1482931)) (node (lf 14027432137) (lf 1035926878664048692) (lf 14027432137) (lf 14027432137)) (node (lf 2023635) (lf 15235514528) (lf 2023635) (lf 2023635))) (node (node (lf 963853893275631750) (lf 1144009971790233646) (lf 972886381901316166) (lf 963853893275631750)) (node (lf 12819341491) (lf 7896134291938117009438) (lf 12819341491) (lf 12819341491)) (node (lf 135804116066455) (lf 954875279242330188) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708850118878) (lf 124809469460540) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 122608365592727) (lf 8926462042) (lf 999902483180912688) (lf 122608365592727)) (node (lf 55531042054213) (lf 1144026463994478636) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 1026937271326900308) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 990910674673270796) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3228009) (lf 140752253517844) (lf 1253521)) (node (lf 1400995) (lf 1026919677798285340) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 95665833902126) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 1022399588717477908) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 783713205641134110) (lf 140748495519780) (lf 11879456909)) (node (lf 99517816152213) (lf 1144040757645852700) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 113256140750902) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 140752723410980) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 98964368424967) (lf 17181687968) (lf 14563877013)) (node (lf 8389107765) (lf 86867861782558) (lf 8389107765) (lf 8389107765)) (node (lf 66526426865737) (lf 1035940072803582028) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 1022435876628267088) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 126452763656294) (lf 990895284463042616) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 117656066375724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563297027211302) (lf 8486529212276024311894) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440961) (lf 792721504877281294) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p37835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7e04381f0904320843ba935d90c6170a9add30519394d660f9917e90cf1a0c3b2458f90ce163c59d8a8303e643340c78ccca683032c807531d8e6619a41c182c90e7e0ef497cc8af11621ff2433c58f25f2219c0f9914ea60b1c543a452ff8e6622ec45f877b0eea22b442a92fe90cf163c59d839519391dde3bb8866a5ff166c2cc863b0d8a1ce297cc36319c6163c54181f3070a4502927c1f322f1471e08e81628b1f334c2c784510ca6196c8e38ce30ed21ccc97f935103121b5436f871f199a2a0c66283850b36214c3bd87b910c222b40d485c10e7e04a42b6856f0cc2199c65e8cd9194e0fd429851c7a38e163c3298765249d4bc626785c2a51707048bf51c787220eac6728735193a1c543a488bb0ef61fec1d38c271f2f2a0c93b8bb68b1f163c140819d1f2d163e9a0858f1f2f4be47cb92ff0ed13e5e97f8ce5199a4c141c883a7193a0d54613871524463e5c32e928b06ea48fc17283b723ee45fc97881c7238e0c9c860528b8e6e1d2445d877b115a197c1bc931d194e4a2c5db5305a5fe493e6728c9d072e493a97cc67325fe339497c83a7193a309c38a868119ba08b49828bb6a5f34be46728c9d0d0e1a046138cdd073e08b48dc52ff87560ddc3709351193a4be43488689184e4d5466e458fa682333439b897912ea06240cd93230b1e33941d586830cba4d4432f86e10e3e0dbc662837909d64bfc671458f999a2a0c0c48ce326b2163c5db53598ce619ec33e865d1962309c98a80db0d5613222c7c7370cd20e3439f858f115a1b2c3bd88530b314d5e2b7853ea68309ec6138bb7199a1cdc9ab8ce50cfa327438a839f0e9a22ec3bd87fb26814d5e13d8c2704fe19544bc83ab26a21c7464e8cdd048a4d56116839323714d0693b8a828b1f19a49a087448b17162c043858ea6a713c42798030a6a30eac3b3534f84da0b4a3f2c7e50e7d4d361d585698d061d9a2b1c5690dbe158a3a3c67d0e6a1c541cf8746a697119c2328030a6931cd439c9347a5f64d1639a87110cea1d1a2ffc5c70bfd4d0e2e7868b08321c8430b47418cce1bdc3a05341a5f61cfa99fc3a90ec14cf6131825d0bdd4cee2e785d3047d221e3bd88870c8d2226323829f111222c43f053398c8e22b445e888690b71ddc42d5337a6362cea99ac66726671cd49978739266322b43bd885311764a72997c4590cf61cd436086c50e8a4aa42cb532d91622152995c46308c200c2954d2a910a94ca6016819ea64f0b9c018530fa61e2302992c6cb0e894c8e2e885d300614c763388ce3263a3362990c7130e8920964478824a6134c243a2531f83360674018531d8dea1cea98dc18f15054c6645f877510aa22ec3bd88ad0e721b142cb53178e6a1d1a98ac0db04f60e9c15f531384f60afa988c39f19394bee97d88ba8fcb2edc1c68a828ef31de43f2530d8d2632c2983c39719394c1639a827326094be698692f912f20a543408244a5f31a0c6728735260e08dc6138c9d072608e466e87190ce608a45db827325f14c3e4508874a60f4c1c986c687184d4c2e20285fe908321dc4478840a6131c5464e5307a60e1a0466e5307852a25e42fb8242a60b0e6c97cc2c90e9a4be414f53038c8e2164447888aa6031cdc2cb86c50e791d1639a8744a5ff166439f92fd90a64bee45e88ac8fc7223c3f152f98fc6223c46152f7847a1a341204783911a1e0a97ac3c908390c7e020825d0402088a18ac3150db60c7a979c10303f14bc6028825f055208f2977c11b02321ba213ec2df06dd02ee34380c1017619bc04e827d0cb94bb637086e70ac14bae2a185490dd14ba6973915f0852459a8bac1250a1a13e28b6d16d22ea10dc8b3516d887210d48b652e7885610d48ae52e5807e05f404552e38c121104964460b8b9e182c32e52e18402088410f92df8e060c6296ec20104414b6e18c83150e0609a431a52d986321c142f183faa5af014c1e7845f0835454e8a98429084e45528a9d15d085e454a96aced908523b6a25dc4bb079e106a969c43b087a125a93ac4bb24e94b46345845f0cb94b2602892c8a59f0144130808aa59b045c09f52cb822e05f409f52c9848200bc20f52c78ab2154c37452c58eae0ebc1b6868d05794b0e029844101154b062e7871d0dd14afe08b8307027d4af607e81eea57700f405d47c191561f0295ac05125694ade12e92b6a57306040fb52b780a2080412052b58482006c04552b380a2097c121481591522052958c7350e2a0e843a652af8896022a956d2930c8a11d2955c8bd10c14aa63ba88be88e713442298472a54f13442e15277859249da949c66b25254a462e286fd0cca4a42952c33b07754a8e16f831c8bdb17342f652a18f5a22643cb529f858a0a4294ec7350cf611643a286cb0b2d4a360c7928c90071de4401529ba4f2218294cc3ed00614a5e2e683f50be94a5637c866907121cea949c0b105254a4610985dca51f1cd442988550ef61dd445688bf0e7218dc3a2528d88ae166a945c7350e9222fc3ba885508ae19ac94386cf0b2d4a262bd872ca50f1cd433e82730e8e0d5e32388bf116222221aac357010a0d52942c2e504814a0e2ba870d25031bcc1a5872ca4ff1cdc2748596a4fb0b2433e839b07721d1c93dc7fb24f322f445d527787020ef20fac381016206aa0f9c1f300fe07d293ac3cf084549ce2298405094d) (ReplayFast.packedGroup 6 0x8fa120c051048109160288244883f014c20f442380a6108a20ec0530839106e029841a8843014c210424380a2090a110c04104414a160289284817f00f405f420b8ba6082a1eac5d107a9050e01f8142828300fc0a0413f807e04fa070c04d01c1039602680e48c2f173c30b415d809e05720afc04f02bd058e027816282c3013c0b040e3809a038a06ec04d01b9037e02680de817b00f405e40c1807a03020adc04f02b5051601f81448bdf17342f745f38b9a17ca30ac5cf0c29184e2e786128c23173c308460f8b9e183a10fc041043d089e0208226844701041114225808208921fcc04307f10fde02183f687fb010c1fe43fb80860fea1ffc04307fd4a5639992948be317342f845f58b9a17d2a04c04d28114cee028933a8ed71dac00a541f81e644a2a0ec0dd0142506e051865ca83301ac099879f0efd505e20f85d107a21ba2a0ac6e9024e503aa09c659050209fc374941189ea13dc018540f8cb2195c0549322a81b46748e483272145502e25784e28bfb19d42fe540981f612c4a025407895a0f3c20e54058146037aa01c04d00a20af2a00c66504260a3a9ffc0530ac54ff6816829923754fee93591970bae49529fcd1590bae43f29fbc4ef0a614fd60c181f8a7e706141a944cb8d0a132a9f8c68527df117c26453eda0a63f9c2529050a7d7432c84c81b320194fa600f8021033d4f9e34284d70d754f9634284dd0d7521ae93c886a915f171c33c871927c9215642a88aea7cb08b42fe53e38dea198439dc7330e751f7644787dca7c30e5c49453dfa32641cc1779202a7bb1fbc45953db88b249fa9ecce831c8a4f5e0d08eb6a7ab49ec1dd518387260b5c19d85c50cf21c641169183066218643f985fd100a21e239ec7330e794f4e82e8fbd0342433a9e8c6810d6d4f3e27585989053223c41453cd9f5a068486253cb9172200c1dc53478e664d1c39d45458a8a1ba23f8c7f127930b5c19d8330a78f195435d4eef84263bba9d8d3b100d54f1615382ad06ed469e3418760a307010402191832356175c8d353c38d0218428c7d18f0bae48329e0c5af27014efe020804321e644c42eb9126a77b00fc02185310ada16f2429c853117a21842de487590ea2284413486f911e21ba9ddc045019e0e8c068478191321e04035539ba73601aa9dcc401098d4e76035939d042921b643688a111654ede42387a991521ea29dac87710b1224e45888930da54ece424879f91561e7a9d8c78b0efd4ebe085814ea75b05e40ad47ef91421fba9d5c37d27530e045dc53a78dfa225645088950da5212e44c884a8f2722a43c948418e2e14f442085fa905b20b43c5c8ab0f154e960c193a38206022a9d0c1050115279e4f289e701154e763e0877e8f0701ac3c1884ca7371e0444c882ea733013416147c391321f0a4fec9fb13fa022a9c7c0fb01154e0e93d83b8a6b70614045533f8d0e0afa29ad27f0dee18ec39c452d8a5a1b6429a533787a20f24295531b870a44fa985c66907061cfa955c2e705ca4caa94ec691267d3e5e38e86890ec11f962e1865fa556214a2c7cce3199a1cdc3398ce5253a197c32786490b1e4c341d58b3b0fca22b445e88530cde3e5a2c7c379199a1cdc3398ce50b1e197c39f88ad117a214c9858b3b2636116465885ab198a13ac9c75327820607da98dcccd0e6e4c6c2cd530da7061d8241fc8a1107d1fc63f88877911e21da985c5af0b6233146588459260d4a7694e867319c94c2643185c0a60f13ac2cb529d999a4c1c658845919c61ccc2c787570cbe4c2494e859aa613193c6718733199a197c0c4837306f21cfc45688bd10a6165c2758cc50b5e4cda983cccd0b1e16c459d931b199a163c2d58cc509d6338c399865f0b324a7642988bd115a1f9266ec1c303e53366372836e90ab22c443147758b8e4c2a339c67310aa1dd445f88bb8e6a4c1c9ad46738e6a163c33993090c7e19ec6588ccd0b2e1b2c2758749198a0e742d68b3a8ce719cc653939b19c51dee38886750e8919ce33786728e9b03e406f467399c61d34613827b273a19cc2e685cf0dca336466e83770dea19841c893488ce71cd49cc8379273a33343a68c2704f64c342cb86cb0d8a338c4bc89750e7a22b43bd88bb253a4c243a48cb10ce60e4432e837708ca119c1729326a73f10142fd539d83124e74671539999c64e640c4939d999a4c9697f9324a7374c64666539999c61d34613827b0e6a25e44ba837306ea0e4437282e505ce32749828ccd2632329c99586870cb94c362288459261a1972239c66b016211ca9cbc0b107c211d29cac4d7098d4e4e1c1931185920ef2946c44701153e5e653928d15051d36988867d0e6a327438a874d11761dec3fd8f968f6b22a43da53918f0601aa3fac85f0fe94e3e98d8598a71b13ac29f538b87521d929c4c6090c694e1e33786b4a70b4c043a253838dc20dba445c6870d75191e4458646a7031a0c3af537f8d0e0aea9bec71f0ebd4dee202925ea6f31ccc3898748a6ef1dd4457537581623f82980c737117622fc3bd8775115a2154980863b0e7d4c6639b84570cce4c629b9c27b0cb94dc613d83a90d221d9c9b7c6e106ed4db697f88b710b64c929b5c45f01b613229b4c3f5092d4d9e13d83a90d220dbc3708766a6cb22f442953258e6e166c2cc863f26494d8e1c9914e8e971cd43a553618106)) (q (ReplayFast.packedGroup 6 0x549e16f8374853f08b414f5525a61e22baa91c2df06e14bfe97f8748a41f19fc907552185020dcaa8fc38b2a3b1be439e551b906e1cb2a8cc0cb0cfe0a82a8bc163238e047c1b855158f0a22b229fc53f06421cb2a89c7810f2d544604480850b294d5e2739356aa1f1bb4a22550d82961c6c2b7938caa17052c38d938c89531164065867f095154260bc8160aa0f03f424d550588be16d2a81c2610485540604094ff810a07c2a7ec6d50db61d84a7dc65506dd53e611691aea9ef020c1fc54f5810607daa79c2c9077153c6277852ea9df4bf42cd54ed8e0a0c62a75c18106b553a685e925b8a76496aa73c3850e7d53963bb88a4a9c70b7c18c54e182ea056aa6fc6f729bb511497e88bca9b718ec39c54d98d261972a6bc4e70a0953563a4929ba5361702a69c2df0dd1534637b856f0e7a533e42a85c0a99b09ec1d7539ba7361352a65c85b118a1d22a58c7092961532645f94c7a6ee1ce2a62c6610dea1ce2a61c5750cbe509aa60c0a101c952fe13f94bd85024d4aa5dc09b257552e638494aaa93f13a4a4f54b788321312a52d4a50b8152d61e683f6a9671c74344875ea9631bb4a5654af8cd20e0c39d54ada51e165c31d863f0e724bec3a2549f8dee14d49478597117e527aa55c39d0e9152a62ba85c0a94f0dac13f828126a64b02a52c86310c24ddc93c94a38e7218dc3a254a1a4f2165ca4fc63f0e89525e0f99150a67b1864200860e8c2b183c30a86490d1a4cf4a4b823ca93b15b4394549ba5f61ceaa4cc205043d20e641c88b6a92f08042f754958792106aa14d44509a250a445b549381964092a48c6ef09d615c49e7548f8d121c7421f844d0c1d523644a88570b2d522e277852aa91310040a38566a90f056c2b35485a2de45942529010a907098c11e548185f604faa3fd32d0b2d51f61c5873aa8f70f8c3fc806aa8f31bbc2ec54779142131a42fc85f113551d630c8728a8e745dc8b2853b21390fce33883f30bd951c613d82c2a79f0f849e7546f813e0372a36d377113951ae133835aa8d30474a33c17702b551960c28592a8c71bbc30d872aa8c315bc984c5352611517e41b8856a8bb0afc16082790481516e29e883f10ad51660be813ea8af09ec1b75455a5de04fa982c66326094f3e9e788bca8a722fc99688bca8a34bf439d544f8cd21ceaa23c18f288d14d699693770a6951363b68794a89705443d48772a6d319c49b45449813e037aa23c5990cbf197c2e048718bb2141441c8870a88b199c39c54438ce21c041fa85eca8834bf439e489189a22242a1fc6ed287b199ca13943ba5fa1ce2a1cc0fb01c550de4148858a86b1a3c9be54338aea49a2a18c57b0b7950be08281f0a85b218c9968598a857151c2c954298eee16f2a13c4eb283b115c2cb540b88b2165a9e7c5051026215a9d7c11d02b54e7e378930b8af61ca2983c4570b354c161f085d8a5c315d439452d98bda17c43818265043d4b16347875e904f209c41f853ca57f03e4071520f84e6191a8d4d1a90bf2483a93fc3c9083d49f630d8728a4e71dac3b951758ae21ca245ec45724fd22c60ec92c4915707640cf48a980864b62450c04d283921062e388408a6b1ccc29a40bb807a02ea44fc04125c1226639a927c912f1c5c9cf48918cee49ca447c479281517f62e385fc911b011c9d748858e6a4f3a441c737260d2206399930a90ff05dc1a948738e6a4c122a1c54322e921a60be92be8bb317142ec4133806e04ca2fdc5c70bf5085e01c8216843300e410c4215807208521f2c03b07c90f8e01d83e287cf00ec1f340b7806a02da059c035016502d601a80b482a3011c0a8414f808e053a0a9c04702a50536023814c826f00dc09b40cd808a0332068c04501a1033e02280ce81a701140694231809208c2119c049046508be024822e87d300ec1f44235809208d209ac0370269102602584088817012c20544078096101a207c04b081d1036025840c8e931cd43a447db91621f6a41ac8b110691e1645e878490bf22f4439483b917a20ea3b7c88d0edd203e446880e8fa322343e847c5911a1f123c7c88d0f1d214644688808f3322343cc4831911a20c240dc88d1035206644c887e901b226440647cf91321f3a3d6c8990f591e8644c87a0900b226440c47f3900a1fca3f5c8050fd51f7e40287de8f7b20143de484390d2210a41cc86910711eee43487ba8c8f223c32343c791420f1a41bc8a1113d1fa645087e89027228441b47f98ff2204a40fc7f91109202e3fc8850900f1fe440f47f790be220a3f3c85f0fed1f5e42f87e68fa7217c3e947c790be1f1a3b6c8ab0ed91f2e455880a8ed722a43b5478791521f2a369c8970da51e1644886d2878f201c1e342778fae09da035c78700d51dfe3c2806a8efb1dfc03547738efa01aa00ac77300291dbe3b780148ee31dc400a476d8eda005239cc7330e711cfe399873e8b371cdc2cd45978e6e165a2ccc7370b31167639b859c8bb717142ed45dd8b8a1772a03c053280d50160269404a75b013c9d6474d809a1d329e1c5cf27854fc626b93f0a7cf19bc9f3538b8d224e2a97bc05125ed509607f92baa67b173499e52f580a64bd298ac6932629471e02791c6a84719ec990527580a649d225dc05309754b7612e92dca59700fc96552e384c64b8a966c03f2599508604c92ba847b014411e423f80a2) (q (ReplayFast.packedGroup 6 0x1b841ba567789de164ab3ac183285d59ce93c9316ace31c5452c566f8dee1ce2b36c02b004a055cae955a1a5de596296bc41f08364b5cad0566b8242047c3745669812e03d495d479b900e1e6ab33c0ed016a1e3440284a5080d599607b81bf03dd594eb298772acc7140cb30c10b026d1286324865309351266250864d0931597e24a84810cb95976172827f06e9596e21383c5026a58c41f1565982f60502b2bc5f9046159560bb826106b11f562fc8231081a201c3ea56538f521e1c0a6822f03620a5406e5651806a03c43b944b1888e12c432e964f8bbe12141fc564d8c0a153420f564b8c9e196c24e5649830203dc15a46978d461a5c32e56478cda18d2b22c7030be9590e40387b2ac83140c1e283e2997704a417785030a620c6c65d47d78d121d9a166c77f0fae0b32b10d6210f7d1e461f187f90f2158fe04480850b2558f60a6800f045d58ee0c081f8ac73110421053ef8d1e4fbab1bc6d50dbe14bab1ac1832c5e58ce04181f8ac631fe43d3562f8306164ab16c08703f158ae0c2835aac5303f49fa56278a361652246c42d0f0111ee23d848d0cb958961298039008e05a49c8451d82de042c29d81508a1b143428e86e8ac470b8c1ac56218f0e08c2b0fc7a10f2d58762f383faac37048c3745619821604d2b0bc205044558562a78592862709a401592ef0626584e2f28222ac23097411e560f8a3e0502b06c133001202cab05c54f02bd58263028634ac0f14dc2c65605822e0502b01c10d034204d2b00c4b30ab6106aaffc099017957f6052819eabf70c9c0fe8232abf3023c06780b52bef1e2c3ca55f58266568c0a755f3811e0342af8c51b028157be03f8592abdb178c28e83faa94f025c07a80dea51b099c110441785ae0cec17944118f2e1eb40a742b580864a32152c5e707fd076e34284d708be574433784c5054a1ae4137844103b60ad431a41db8d0a135c22f95d1099219bc0ed865d0142131415286b9088209bc02984170c5a1044a53484390862292af5c70d0aea14f2af4c70526a614c2af3c637262d570643685d8a94f570424d849d07f6148ca538768854b1a1426b845f2ba213240ed866f04d603e415255e381d64462af0c17d06060d72ae2c095019d56fe0768ffeab7b1eb40a6441186b601fc95d41db88be135c34285cf0b9a1b8c36e81db04de18d422084c7098a0784af041db8dba173c2e986d709ae19bc22f95c10d0a1ae420895bf009a0ab40f080d903b61314ae995c52b7956fe34284d70cde1ae420885cf04d61b7422f95bf098d1046af1841108be574426455e582fa0c72208c6dd0b9e117c26080f9055a104406e927f012e126aaf1c45f098e13141568757075d3dde7bb8f110bf23e2aaf0c75704de575c2b385b6abbf1dfc315c7f70c555776043808906b5573e04095ceabb7020403f835cab8b19bc26b86850ea60d54aed95c50d71576e93f805304de110431a8703282e0be42fa55d98e161bb439588a3113a21dc9bb85fb0c6e1ceaaebc17706b55756a36873caba750442b242b588be574426485cd00a657041aa835b0e0601fc0bb817d2ba6105415a86e10dce159215ad5d50dbe197405082b51142075413f812700615756a09865caba749fc20f849b00524aeaae8c7570ed1573e03f835aab8b09ac22f87572b8956feadf95c7810e0d6a93fc43b24fd1046135805308be5704208808b02ee159436c86e70dc6571aae6c711268a518cae5c83711810a9632e82a505a557260fe8214ab8f4b1cae2c4c92b870ab407c82d2ab83010c01e849aab7b09ac029845f075e56f4adf865d06d60d841b682d3282e01dca7d55bf8ba21b8c20f85ad0992076c2b255bd84d6020c1695249a49248741da91f0ab770dfc39e54cd86ea53341b8482189a2208423955b9871a56de334873eab6b05fc0a255b3a5f61cfaad8c0b1035d56be97d873cab5b15bc09884e70a0d56ae07e80c0ab5305d40b055a781ee038aad2c1332b471e7c3d555a18d161972acfc3d50061567604c819eab37027c0cf559983664012acbc33b05ae565609882f4ab271ddc2e05591a5f24a9241dc56f10764d5aac7c25527214dbe1d4827b26de4a72ac6c6ed0e79562e1c686f7289d56261b883730dc219543b055878ade17022eec6630bb9561613d8376ab07115c23a557da72255f23dcd3650f7156063848748aaff049427c8029033d55f64268586aaf721942e0557986aa4492abbd41306dd55d619d82d706f6554a416c82d016d55ce1c295718cce1cfaab7c11d02b9557e349955e9077170441d8860aadb1b2c31f8596aad70e6498e556986760b5c1995519873209cca8c5567918a22dc3a587490c6e1b0439c55658e1254eaab1c7050dd15586345955f8e421064307555d84261bf42ed555b874221caaacc2d711290e8e1d195578cfa1d2aaaac6f70e79554e10982f2aaa3063caa7c4e90b31553634883a90ecd17761f085dca54b0dfc952548983765224aa5c4590cfe12aaaa4c3450e59551e1b386e8aa8b032c8085541aa824542aa1c385228955061b190ceaa7f4aa42cd553da6961972a9dc73925f61d22a7dd41306e91d8e3b187650dc253eaa9cc7210dd154de22f94b78d1652daa9ac7030bd954ce3218596aa63025c018552f8aea1cb2a3ec6f928f94ac633d92b0aa5b199ca28552ba51e4c92a94c17302b5) (ReplayFast.packedGroup 6 0x16602380591fed08263c1858480b7192432782be80b339f40249017009640c4104860d0a4259ac02c93a3206d01662af85d50826012480b9655204a39f4025903104121834290966b0c1240fc2fb805b00b21c9c3138851109a23244fb815e8abf104c02490172caa409473e804b2062082430685212cd6182481f831f2026157c81b872712ee5a6c177813f1fd5157e02490171cfa012c81882090c1a1484b3593a28a43012c8188049202e0824304903f0c1a104c2af8e7d0db61c04b2a831f204a404c4e890370a1a148481789711fd508260249017009640c473e9389048200ac104960b0aae4b240af560b809640c402490172712090401593a3206e4adc80984130abe1c04b2a902513a240fc220863493a31c044e88727205e25dc29482ef1fd54e8e0bc960aa713012480b92b72026012c8188089010a4e2481b854f083e00b40af53898092405c130902504c640fc04284130e4e25dc1778feb205b045409f44138abe012c8188e7d0e0a104c16f8556882727dc209855f0e0a012480b804b206239f481649f782ea4042464c55f09f6012c818805700b614dc2a78587206d104e209804b206210fc21d80870abe1c1429884ef09e6057a209c0870abe1c1402590311cfa0454209902505f62322209c55f009640c421f8089010e020c382841293db098c9c449d18e4e175c4fb49bd87920fea2afc04b2062157c2ad903c936f203c426455f8092405c025903125c640fc9d190370abe021c044843b02be40bc08a8feb0a0626f4393835b2049157e9d19037009640c4024901725c640fc2af815f02ee409439389bd13a215bc4f6455f8abe00b408a8feb2d8e1c0c1fd902f0a0626f44db87270bae40941849012ad8f157c02490172caa409439389bd12ee140c177902f202617ac1fd53a3809640c40bc843f0b2125c617785d712e1157e0249017009640c473e855f02f2153c21f902d82be00b4b35860d083d104e0249017009640c473e8413048200ac10488c98aae057a209d0370092405c0259031009e39f4304860d207e59ac393815f1192104c045455fa02205d481b8049202e012c818804f1cfa5b1c304860d207e59ac0af815b0826071c816855f29d640941da8727203e23249d156c78092405c02590311cfa5b1c016802b023e09042ab8089083d5b1e0ba8049202e012c8188e7d02be056c2ab81c7041240b4120855f84be098480f83b52049155e2ab855f0dd15b163cf8132a593021c04292c8ad87098412056b9822a05cc0af569b82e605dc7f582ef20495a5e100821eabd713acaf5568385ca09fc1b754838c2e520c30756718bea09a42f6551b81fe041c24d5507820a541a537c66f14d71384530c0fd0939296607b946e94af1aac34f865c943f29ac50f8a6f14ca295c53087132d0615d451d8a5894db040c9fa4a5b89d6167251dc39710e60d14a8d88c0943f295c52d868314b2287c9a886d50dc21b7c36e8a6d2d3628ea50fca6b03e6299450f8a610aea45cc52c8345029644bcb5c818502c152de0a590bc94af295c5324a6983020d7252bd6c314de296cb4b8a5f09de295c45988ad106e49e43bd8a692ce25a0cab096a314d618642b687090e514c2e22f84d7296d295e9858a572d8a29b2b4bd30b14ae29b4b4b837f2aa95a5eb618a6f2d0622cc456883724f21dec5348a6b0e1215ec3a287290cf61864ab08a5cace3297433d9670a61729ac16f96c314de29b4b4b87092d06227445f87450ef619ec5348a5d14ce558452f861926155b0e53696c3070628eab61ca6d0e3e296c341876726a229ac52c83452d860e440f98ed30776448c3fe835526ee0b7cab1955514bd5b0e1c8968306f25aee1dd96958ffa4ddc39e4a5b94da5a54b5d8a6114b629bcb618a6aad8b5a0cadd56c38e1256043a2839d0cf6287c2d68a5cad3b07642dc5697a6ee5a5ab4ad683117e4ddcb4a4a678b9e1c84ab14a638a6212442974a5bad762984b4186830b56298c52e8a6514da29ac9848a5f14ce295c1bf834b0e7a22cc45688b7117220dc9b287771006502c2e183c10d96133c26882c50e56296c30c866f0d71299e277871f05be1c14ab192c10b9a29a4533969d14754c262bd9308aac713bcab156c191361cb2a96d52d284d5afea4d87448d7f13acb5b46bd8d7e192435e56bd873a54eaa56c4eb0e2652b244bc5c7112d5aee5318a6509d65a0c5368a6b2952218c996937729b6165ab5cc1f321355ade39c92fd28155ad634785b126a15ace38685752d631ce4b57d46d0e515ab620c95612d4615ac30b93ad04c600ac11e56ab8296426ab54c17702c15a9ea36872cad4b01fc0ad56a388321c842b05671ace21d12b50c09906e54b462e792d0ad3f0f5c2ec52978e024a5ab4eca6b2d3e5a7452c569fad0622749bb94af14d95a7638c834528c55a6eb41969b14de0e5ca5788ad24f221cab4dc3830cd25a0c37487070e3e298453583450e7622cc41b872d0aea2992b4cc26505a55a5eb419695a95e28ea2fdc72910be17eab49c7e9106e225417a84ff0e595a4631686810d694df6341937cad1f1c9c282568d910e1f62b45c86f10b1089e1348226ad130b5c3c25687a8165a1642d88b70e7d21062028840ad0729b43768a6aad031864a21567f872e2962a5ec6e72cba52f41ba567d87d60f52b3dc2df25460c5c0be8140acf3)))) (q (q (ReplayFast.packedGroup 6 0xc4c0848021003214dc0a887af27225ede073808b2f5b060c88857a585c6417c9d191db115247541e2844d02ce042478e962306124b6c2fb97212f3b14dc2c5572182a254e6b21840a86130b8c2268025004200640158591061218d4a089538ac470b8c226870506325e64533863491531134015802d2c3a179c11182e32c4622a29d1c167021200ac016851d0f561e7c9d191d52c3a179c27d822329db0ba409b53a38a3a1eac3cf81672746598c2ea82e90445227e0b3804706260094225844723b24754b2897211f890c4e015824700d2227c85197a52392094c12d918723c253b4220844d088e475c8ed91d50626417cbce82e9067a088c2ea93a286275e948e4825b23c2094c8c3824d233a091c0158f1d062553b6bd291c904b647841299187049a4674123802b1e3a53b4189d7ad06255ed6950814ca747140c1e2851d27460f9ab09c1832e5553b6a7685a323b953b6bd2961305c653b2b09c021003200ac01293532f4a472412d91e104a6461c126919d048e088cb0985e70a620904bd291c904a6461c12d91e10bce47542ea84fb049a467403485f70c12475c1e283e71012205420585372c5e4442301c6030d0e08fab11c447005a0614bcc95ed27e6588c18e8a672f67179c31a579d878a01a4032979d2cc6140c2ea87a3101e0f9abd8c5f704815ebe8ce97ad8c0e0902bcec53b00d20194b3185030f3a1e8c3d38815101e202cbce8584af5719b42f657a983024442bd3c60904815e9612397a3a9d64442bd0c23d23395e7eb849018af3b01a412383c5080e102c1f185f709a218d422591d8aee30684bb8579b888e0feabccc1852f2f11342c9579583423f14bc9c0fd2f23124405e5787af1a3f122c8c185089a164244fc89f2f0d5e3e010801908864e82bc6c46b2f1703f405e578982ea444244fc247049a467412991870672045408f889eaf0f5e1c8e456c5ad8a205abc3c177048e0d6abc2c0fd25755e0e06f9018af0311ac237977f817a3f12bbec121005659acba79612aef709048ce577989f6140c1fb91d4aeef0f2421d83f6aeeb121c271458d888a1632bb9c0f108de02d2bb8c09101695dbe38f85ab2e495db62148406aed709bc045576983065d9e07b81f6aecb11bc8ee851723a95c1e3fa87b0addf059cb8396eeaadf06f4ab75763811e03a40675761acd60572bafc43f08355d7608e815eaeb7025c07a80bc924709a496149219246248404557598d1e1d92babc4490b2557c608b95f0891b012c2465755803200840455753802e007c0455751a5de0502ba7c30905f21ba2b96c1d32e595d3603f80830b265d2e2778594ae93576c9fa574780960f14a3d574584de18d2a2cc30328b15d0e18192caae83026c04e865cae5b152cb96573f8bce0fe2b0ec4472c395cf614e80ccad2f0974b4b573b894a033ab9cc1b305320332b9bc081011202f401483f6ae6b06ccae256ed806e5bb2b99c03702de10d4b765731878a17e4204572f83aa51bab07c1172c1d02de047846f016d5cb60bc956eae5700f407e808a905b10bc076846f011e20b426a5729884e0f1420383e32e4f1f2c40b57258d1e1d9ab91c6ed0e7550d62d5954ca70716aca1a42af8e2a0e5c19d9383262d0a9e15382af0cb95c8621280831012590423580bcae3f074cab7571d8a76053ab8dc10d05de04ca18fc5e5063d5c660fe87d30f8e0854164822eae2f1f4c1195715805e088ab89c03902d6011c21c958ea80b12f4a0255f182fe57c2b88c4c108355c3e0c194f52c5d5c3612481fd04315c2e13782670bdd5c262609448ae0f568c09a570581420a9c070570388761304a4a570186160d72957c107255d5bfe155823f004e0382b7ec03b08624e42b7dc09501995be629d8eb2adef027c99156f58f3a205420456f385da05b409956f182ce5bbe085814caddb4e443d18134add703d404b80dcac4f05fcb1356e9810e58cab73c0f301d639d2b72c173022a0502b71c1032dc305ec0fc56df839a0b0ab6ec17b2db703f40fc56d99d9e3b4c1db8eccadaf173c2e695c784de571c31a560d891602f2af2c3552bca0d6a9cec1fd2739572eae5934495571e043be878d0f3e5832554caab0c362aa2b6ac52509220ff26e3cdc71b915b4e1838970ada305f4b67c26b06b55b3604b80e0ad975b2c796824b1e295b2e12c824f1e011fc621f87f0ad933a3429d8e7ead8f021c044835cad3705d40e381ee9abb05ec0a24d5b9abe357430d8d5aa76f053c9db8584acab03a49c8502d82e640b264dc345193525c62e685d312e13ae601280bc9d033afc75c82ef1d01582e2eb8ed6a747203c3d753898096011c75452c9804a04fa6e3c5cd0b9e371c30d8dc4a07f1b7437185cf0ba2159c2b284b3083940de7c387271e8140c62e785d3048121c633183e110e13e367ba85031f1940be2758598a04b17342e8851707f523663fb877e8fe3173c2e88547083d1c6638c8393115e08b43f848d791ae2364045501389063fde22183f89fd70c9c74d4f37999a0cec6944783807e1e0a77ecefd1d2a0bbc7a34eb180ee01e40fc49f782fa05124f6c06b0ff20fa24e8ceeb0bae3cda4bbc10109c525c6133822291933b3c76482ef1d050b6e7bd8f890a763ac2095c12b05b60bd2428c26f06a51e0e08b80992645183604081f88abf146cada452188b2166a209c44113d9) (q (ReplayFast.packedGroup 6 0x581cb7641578a6e3f1444f80ad0212417c09182b323b605bc09a879d0f521b6436a83092eaa055c85181510ace00acbd397a928190c26084816f026a1e8cbcf8313005a039cb9996fd23b247542f184e107f10acebcf83130212008400c802d089a57b48ea82b32146059cbd6808b01ce588cb7642b3889a5e7c1898109004200640bc808b01ce0accb7684272c2a475a159c11d21a2024400c844d004205e4045806702da44448e492df25b603dcbcc91d9203214dc2a791d7078a599a091d05f1e3a048c0b3816f02da428c8ed91c92f4a59aa091cfc5113e02b482f81090042006401681350246039c07880e92222476480c844b25be022c8ed817503020a348eb84b72eca0662146d0a30f3a1ea401b8109004a00ac0168f1d2e3a1474bce81b1281a0f1406f80dd0c060acc25891d4833300940108019005a12dc20d80df039a59b2091cfc5113e02b4084905f026a1e8c3c7879d0f6a5e7c1849187006e0c4c0128021003200ac0168f1b1e3a5bb4212977d08d65ebcb998431085647548eb83f726a65ee4374812321a25e9c048919d016607f4146876f08aa11c441183c709da0662bdccf1d0dc2181420f92c723bd5ebe82f80ad1f8a227cbbe846b2f3e042418996ed084a00b48ed97af23aa0fdc28b91dcaf5f1094b11c42f2c455df6bcf810906265bb421281350f461e3c0168f1d016a0034048808f21a2406408e81250246428c374977d23b659348eb84292c455df608483132dda109409a8037005a5cccbce91d923ae12dcbb2c6050839227ebcf80ad0612461c82f803706260424010802d09f6227c8ed816f0a0647548ee844707ee11ac24191d901e210d49c8877d0f461e2c09980b505de023c8e490192c92444244fc4fb089a5ebc888412f830a2142056c309230e417c05684fb025e04c488897651f8a068486891dd023a049409190a3113e5df48ed97af83061652bbec89f008e13ec01b8313005600b478e85032ef2475424183fb23b217542f180f1086a1ba43be87c12e1a5ebabb2c025004203f405e88a923b6140c8ea961d89224772454c44d2c2502b6888905f1152582485181670612461c01b83131e3a5874868812502465df47e291dd015a5d54073810523b25ee48ed85950b261464bb285170dd247542a6842f2e8e475abdcc10523b2039c0b38047006e0c4c084843527221e8c09b95c985d20bbc53491c8815b417c18488a92c12428cbbe8fc523ba059c0239187006e0c4c084802b030606048ed91c9062a0bbc09b87a30f8a02b410a95c900264674bce97a723ad5e7621593a2815b0c4c05680b127225bf421a91d523b2120c6528581194d5df60129784ac3b00940d097851f895826010811d21a206848888fc502ea5caa454c083084a1104225844d088e475c8ec91db23aa05bc44f96092145227e22691db02de111c8ea844123ae0f1422591d9084a020c08480250a76227c40a87a92eda5c7425184a51151582601b8313004a047486881a11f8a59a405e901908d65ee2184d05f006e0c4c01280210612428c08e90d12f3a44440ba977d2c3a58240d08fc523ba5cac07e9669017a122cbca8441203211ac8ec91d523ae5ee60769746ac3b05d401684fb2c3a475428191db2f6f11342ca5609a0be0c24851977d2f3e44440ba979d06260424012802100325824b7691d501ce022c961844b23ae4764b2d80f108d65dfabbecf1d02de05b48ed91c92efa5e962a89798af3f00acbcf56098612428c88881752f3a417c189810900423c74b0482b523ae039c02596ecaf3f012c02491d72f4e4672bcec30921463c7421297a523ae58248ea843123b617960bc961486133c7418491d7088258248ea85e5086210bc8ed9623a3b2444496fc183020a5d522f2c30923ae1104015802d0bca5934b11807f2f3a087c11082e325bd5e760128021003200ac78e979928225d3c1ac562380325eb496145e58056476c2f2821ea5b701fcb9581051f8a11bc8ec45e5a5b6179482f8f1d0612475cb0491d502ce011c01b831300320ba4171966306321e8cb119390a5b73c7418491d72c124754220905f02ce011c0a3803706260424015822305d20b8cb31879d0f461ea43c3939101ce5e7496d83190bee182436c919d281a049c0a6823503620314bcf91deaf3b0064b11c0e72f524b0aaf4c0250042006401595e8ac1311040128021003200ac016961d0bce4d4c11182e30e0a58243744309a0be059c0238037062604240128021003200ac01697a50612476c06391d5088e58742f3973f09f64d4c11182e90e0a04dc2978a630f46120c7e293912c0f03c48ec40c78a76059c023803706260424012802b078a140c9d1966305d2088c2ea83e710121f2c40a87a9018e1df29d1c53b008e0c4c08480250f3a1e8c40a87a92722031e203971d01ce128c06388a983625e0a184d7a52746417c0b38047006e0c4c0158f1d089a22a48ea83c52f6e1dccb0388150446588c171830925b617dcbce840aac0f17541e28167008e051c01b831300561dcc03588150ff20f9c27d97b92c0e09041ad940cac0f11342fb960708155ee60a38185281a18b412057a58856109c8ed88a923a94e8e82f8167008e00dc18993a323b6113445491d5078a5ee4bdb806b0ff25e942ea83e709f6162abd2c02b2f4a088abdbc02100325edabdcc44d008e) (ReplayFast.packedGroup 6 0x10ec8ea97732f0e0f8a063c0e7017a008400c80c7010e104a22ac50d0815104e05e80e723be4444158c1c903e1031ebc4808a817b004c8f0812323b610e40ab905f0626042401690a3008e031c05e91d50a065bb415885370a76477c8eb8413087a476407880ed22223f1480c830989820734a5342b188720acc39397a3239102f606390a30026478409191db0872055c82f82b1017a4442158c047006e0c4c084802d0a6e14ec8ef91d70876106c20984a309661e04b7691d9105e15bcbbc846b09a502f601280bd1f8a03f427640bd817a475c21d80c72146011c00991e10246476c21c815720be00dc1898109005a0c248e481812eaa039c07b877d2dda40643c582b08613475c21d8439006e0c4c084802d0e4e0acc27d977907f6175418491d909064772184c04701e2577a159c1352766161a05ec0c72146011c00991e10246476c21c815720be0c4c0848025005a0c2405e851d0f561ea43cf813523ba5e447e2965123b2110c2419778817b417c00991e102ae048c8ed90a3008e031c1848439006e0c4c015850d08aa3f141599019017a476425280ed081a0d4e403806a817b009405e42b38056004c8f0850d018e428c09191db0872055c82f8109091a4674a0682b3065e474c1a981cb05d2529c09984a30f3a2054206448da14600ac11e82b723a60c94a7591c888ab00ac00991e10a1a031c851812323b6055c82f85e3047a115407880e923b24064bc782b70302474c19291c888ab011c1848439006e0c4c0848025091a1dccb76878d102a1ea427d840d111a477425181b108aa5e0a2f1c0c72146011c00991e10246476c21c815720be00dc1898109281a0accbc7835323b20ba407894188a1b17dc2fc977a88ab023c05a846b0b410c2621c803706260424016808301ce03f407b848d2dda3f1480c878d05635de4047846b0169031e85180470026478409191db0872055c82f8037062600ac18491d70a76444406391d50562039c07e80f7020a12343b98fc5203247643cb8815094a57cc20682950bf25e82063c12323b6004c8f0843902ae417c01b83c5018e4e8c8c395c92cc50ac600991e10246476c21c815720be0c4c01682b123b25e3c221818123921c9c8ee84832ef20fe42c385d50c56213a05ec48701790ac600991e10246476c0ab905f004a11541588fc509db5e448ee42b18026478409191db030247243938087008e10e40ab905f006e0c4c084802b005a3c740789651272247743d4884d02a2161c15983252ef24bdc11e91d308fa123c158865c88ab011c21c8313004a4774bc88fc509da5942184d0a3004a0c24041843d087647648ea978108aa048c8ed905f0a06011c00991e10872055c01b831300564e443be87a30f96598c1f4c3e905d217542eb8223230d13b63d4888d036207c222ac0f101da3f14b349018861344448ef83090a6e428c023801323c2048c8ed843902ae417c01b83130212009401080190962053c3d787b32722202c073808b0302472439385870a0647548ee979508a912c60d881f28613428c2588309036207cc88844b1805a011c00991e10246476c21c815720be00dc18987af2722477c209c41b09665c448ec80ed20310c26016841f0836128c85180470026478409191db0872055c82f803706260424015814d23be12ccb8891d9203203b43b987932e6a034c8688295047a467419791d31162478a091c12322210a36080960c8247055c00991e120be00dc18980210032060c1e391d9086e048c8518047051a475c8ef830908265cac0458fc501ce03dcb2890190f261294b9a845599ba4342209c18329e90c260d881c3039a434480c80ed012a12942468797019d0a368ef843f030650aa091c18302460c248eb4123823a434400991e1078e476421b818302ae417c01b83130212008400c802d0096048c8ea84452c125cac0458fc501ce02442468199adda1e3427d80b508d60fda091c04b023a434421b80370626048c7e281a1012203c49d89772824704748688183006e0c4c01280fd024607c4b3481b1203203b424687972b89055e00991e120be00ac0b2806702ce05bc0b691112146476c8e4811d024243440ab8fc50342024414691d50612475c1e2819923b20f1e22492de861310fcb0a428d823e00b478e8445051a59ac28683fb0e060d62146c5510b25066678e846f2ee61e3440683e507c617542eb84fb230e088cba785510b15055e82f8167214605bc8ed911100ce059400991e1004a008401580fd2e5610fc222844923ae47548ec83c502465e340ab88170f960f942ea85d70442461a0abc3c52e621024bd8919c8247128c25291df2032077406f4013a0be0084091801302de055a009c1230042004c0abd1db11524442056c4fb0b29004e091979f015a417c1898109003200b40ab81350f3a1e8c3c3880f03320a34235961d23aa10c4b2083e907c6475c2ea801308824b0c2098635233a17dc1199111056705d40c0940c851b417c056979f024600b40ab8eb903330c4c08480e702025ccc8ec415789f6140c8ea91dd088e12441fb4123a0be02b4bcf8fc5113e048c15991db02de0f1c08481350f461b54189802d0612055c0cc96ed2e665bf421591d923aa475c2f1841b09ae0fe20ccd75523b605bc07880e92222476480c81750302066414691d6878f0c4c08484250896))) (q (ReplayFast.packedGroup 6 0x2a1c1bd8a54afab063c86545f38bde17cc21d83c90ce20fdabe9c70d0ae21cb2be8c619041a17babe4d7c919ca0cec6a457cf99220e4c6a557cd8202508292bc40524ad5f2e2b89170a8ef195432c865b28ed482e89583b522351e167a18f3f0f0941a690b90690a06482abe4c34b068a3282be3c4e90b395f16027804d03d50f4e1e984f88e9b0aec3a682c2a5db4bb49d6856aaf870b947df8376824700b409157c18696327abdfc35b06354a6610d9298af7b17d4b38821eaf7719bc342845f27e21314b3489bd09355ee613d83a706ed5ed622f866f27e259a424e57b3a64213aca3fd47f117d5ebe04c80bea51b0b7cbd7811725464a3418c57af85be59ec110808504ce050418c40a7814e067abd6c27b04f95ea606a84ca82bb04540ae57a7ad5205840b98318af4b2b2c6af80b117e1176e33086f50bb55e8e38486ed0ffa1fec9bb92792bce1ceabbdc70f2ef55e86020807b007e01e41ad8314af3f115ca7794c4af3b579418b5799805e0f44a415795831e4c92bc7cfbf2cb950061bd82c904e65002bc6c61b115d5e2e220841a9f7f009c015819e870f02c41c38fbead4302fc04d96a0a937526c98b5789867e1c3c395571984a65c62159c16f05655d1e2139746882705a42094a3b8e1228eaa0bc053282d26de21589b6abe710e4af954d78dee535a426c1b31099001e07680068c1b1c243065739812a5ce2bc3c1cf03e559b603c966caa530454a9453cf8df64f3aa41c6892905472602791c8ae3705b4b8d401381da004ab9dc0ed2e755cc62199730ae3b05acb8e40b781da02dabc1c1c303e15c060be9700adff03e4b7f55f981d257e2bc0c17b285d59261379648ac8310acb20566382d6598ab2bc24f2cad518e3859462ac3709a4b0d561989725862affc2692bfd593e225964e896b110425a577f83065d5aaf4c13b2bd1583e0bf960eae7f111cb9f577d84c65e9aa1ac71f28695c260eb9708912f19dc44b56918cda5a42b00c43d2c01578e1328220ab7f03b4af1471181e656fa2fec7110bf922360b3888ca7831c7c9e04543879a150a434c03f10d15c160bd9604ad9b03e4b824059808a01624dec43b137903d607a96cca04b111481247d78e3a1f5aa4ac43b2929501e21e9406a5eb10ec97a52dd80824b72a41c71d29054a5e1719296aef70d1439543f38c620fcabbcc4e50b2d5d9616283c0ae232fb43348ddaae0f4aa498b56fd89161aea9adc26b26b526de0b583c50a760f9c4db8586addf59741ba827b04790c2e0be814506165d42091c3f702460feab33c43501e61dcab26c1010181588e38085f2ac3b10f42598420ac37111cbd945158a2a14a4374561983ba50e2b0ac04702d61e02a9ac21f2a6a0882a0dc0f901c25c14a0d561184c6181c31a560d81f612e4b04c1d72891581e32684c8854b111c15255ff8bce088aaf9c25b2bdf05c43c055ed81fe5082aefc0f928dd572632a865b0999571608281f8a81b1e2c0ab53b38202122caff53b1820a4fd29d1c0fb01c14abe13692aea743029c052865ca5bf120c28b9776a5b7029c23444b58c0212d420e529785c200c28f0c2012c21476e25c91d981f6138a8ebc68508be4756337865ca3a7199c22b8470a39305d49d0519d8e3e469a8c3c691075a1d82851c66f08be4fc480cc2a71e3b03e445048b188a611c2454d47d05ae545244fc43d083921fe0bd81ee909f14b4295870525992136b9a81112f69208e3c987a9019e00240a642c1810657ba15cc2c10caa0ae2407cb630b5e365a3eac5d10b9a0fea3dac0f7289118ae07e94208c1b1bb4b5f460382165bba2f1c1672c3116260a08a67027d14762ad815c8a1b4e44426858889db19b42f744d38cda17c2246c72705de331222ac0df01ba128c14a87d488270d44b83814c87d30494b0d4157811e055a002c00522210f1e3389296800b0014189c0850c19055e07480b4824719c42f740c783fa08ba05ec03b085e4e42002c0052221004e04a973a800b001408d8119004200b478e817b0026476405e97552e563f140638437085e10d421491e123aa476c8eb95ed2c9a1ba2063c11721a2045485180f7203206cc048803501ce011c18980c723ae5cec3cb91dd0f0205acb1391da818f045c8688115214606cc01a80470626042401680c723b605ac3b987930f5257140a784a30a6e106a063d62723b902f604196e10009004e002817b022a428c0848021003200ac1e381052f1e476c04591d502d61094225843d23c2475c29d83c503e206c4b8e87af10361152002c31302120094010801920be00dc00991e102ae048c8ed8439017a047486880c7222205d400291d9020a5e3c04591d5087a140c8eb804b2e8e5bb423581a12efd001605e911102ea048c8ed905f000a140c8ea83e9009601148eb9019087603dcbaa43e9a0be042401280bd023a4344888812323b6001428191d523ba5e540ab801323c210e418980c7006e4e443d1813305d200ac10f918705de21fc8e44007836e5cea002d111018e02f408e90d10026478409191db0872055c82f803706260424012802b000a58240d080831f8a4774bc596692f2211ac80c91d5008a4e443be87a30f960fa409b4005817a44440ba80c70026478409191db0872055c82f83130212009401080192dda04d40258045000a001c3d191d720321e3c40780f70116) (q (ReplayFast.packedGroup 6 0x4d944018cf1188a0d141ca8b62a5270ca43788bdb154e35e4a5788b910064a4c6784b63afa62d8c6b358b78c5a558213ac3e104e962d613594eab16747fcae7963b227d62c607e963ab15f1ffc1dd4b7987060e04578432986520d145bc84fb0ed2168c91095cf2c7645f2988c39b065719f498b88c710064c42194c3291a4a1c24a4f8d3486532de47098af309d21cdc69b83450e1e1bc427d87691c5a168cc5192211f2622cc45c8837112a200cbe98dfd315e0e54194832b171a471485f826102b20d6ac57ce2d303e2bcac56c895265a54cac55c68509ae1ae2c54c0db27e1629e33e9316b08f135cc239800b14b59cc45658a3870a1cf2c50c37b1131627e954940ab13b07ac0f3809f01c15f56bea8cd506f6303aad7c67d07360e14ad79316b1371a1c9b95899a47248b42819072b12f19a41c1949ab12b11142ca58938aca158c27a841cb123097c16948878b8e116444350a3a1464f9ac47c69126e5556666a95591a69622eb4988b2b107475c2da56bb870a0d141ca96bab0ff4be41dd587b8b46612e0f9917cafab0e141bf8a7c96ff168c8be4b7996f21a0c5bf8b8b310a37ec2b884fb0b16168c70892650ae21bc42d88db127b6215c41b95491a695f2e2d1917096ff2de40d881f315e213ec2d18e112faa2dfc1c08c0eab2f1d5c8bc4b7fb0820e5469a4b798de22de45bf97cb070a1cf445987e9106e326cbe98cc32b2e346abe5c6f114fa2b4c1bf834b30961cf25bcc4fb0b461bc45bf97cb30fe623c45988ad117220dc9b2880331160e145bc82df312261ec2b89549310616c4bda587b9a362fdcc3d8c68b1235ee40c4954e96f31bc45bc85712a922d12c45c8370de22b4c2b89549152561fe3788adf1bde0e142b8873d116620dcaa48d24af972dfc27d85a30cde1a0c0d881f330fe13a4c4788ad26ca5f2c1c2818f0b3a432c89f8edf08a262261b4865caf9713ec2c585a32f962b4ac3fc1b103e613ec2c597cb1bdd2dfe341988531121a0c5bf988f115a4d945b188b9100622cc41b8a2f070a2d14c3f8b1696c7613ca1a93db16c52dfec428b7eb1131c7c27d85a30d0606c40f9988909d2623c456936527b6622c3b383913122063c86583853081624627d85a315725ed626b97b4b11f1bc4440873d311b0e14525588b8b5616640c78ab8b1133004c44956b18e962260d881f3075245341ca8d24b10f18b435c58858e3e16bc9a858018cde135cc005883a7b633fa9b5c6830b62135c9b55881901e2d8c2d58b78901f06c42d8880eb0ff19bc378834529e62cb41ca93db031a135c628587da95e1ce43338bdab0f70d14a794c4599e20d145ed8c4530f30e0ca79587789ae61d622f849ab0e751b4aa454db89d24cb49bb97e50b3a536c6bc587183c61d5c0f2465f8cbe4f6ac37c8a710060eeaad2c10b02ce5692c36c3ad0b625c927d3c1a71f4d61aeae7963ab0d3197caa757dfafbe0f023efc7df10b9618ec319548b0cf517c9ed5865830607dac31d689113561861d49456ad131c3cb44585f8d12183ac2ec4cf0995613e38f8691309d616e2d887d6b0b34bac2c5584f8b5e613ac2bc043008217d2beec395077d0fdebee83f6b0ab1c7c2b05853872a0eeac28c0f71141326e1a58c9ab09f0eb43b355498e1e55229e7c4e9279d61360378030b09722cc41b97d2b01719a4a5782c904e6602c45a568fa60a0f84b47583b8ae245d4c1d85048e4b204c37b87330b8a4c141f088950e4a14123f5c7eb117153ce1c994f2b0931a1c1d75847acd2131ac04c0532822155c0935293868a607a1eec28721f90f6613982c92fed0b2eba080be84eb22b49b297e509d222cc40988b5104a6024ac1418d868a5dec1dc8619058a1ae20c5c0b10cce1bdc1c2873d1172200c45b87bb116a1f74412981f03560ef40d7833906860d040c6818b059604a418d820d2526191413a847507ba0f62c22c37706e60b7c1c758439a5a0e4c63d5841b07a4532c1fc1a11f6d60f61b1913eb07718641eb85ecb07309ec1d38372b06f0b7cbdc5835915a1cf2c19c4530c8d60c633f864687b30f6493947d180a2014c30b422f845e1f443d7582f900660b61a283baa9f30e4ca7c582b872a607ac14c3452fa5609e38782d72d25609638194d2b047063c0d4582183124dc2c0fc3850775531ea63889cb03b0ed48a6581b821a04caad2d5a50299606601b803b0a11601e2e39806b02f04a428358158e060fcac09c66510de1f74c08829107ae02ac24c58118cca1762443c677110d603e01783ed2f7945d63789174afa71bc4be9580d87f612628bac70d22e9602e3ee82908f735f943dc81acb013068428458078e2e2252c02c6890e3a1842b49c6f12d25600e13c823b04150fdeb2285ef088e0fdac00c45f09395ffe1d9914caffb193435c55598e1e5562bfdc72127855fe6aed92b8a047032c81157f7816219ac14857f5810a01fc16957f384d60b4abf8c1a7227d0f2e1e58468afdf05f4b0257ed86fa2cf2bf5c1a321855fa622c859caf835f04671833b1a8d5f061a297c0afcf0e0458f52998752434e13d8372a0c31c0c94c4493a0c2434c0d08fc688ff11fc249865cab0b0ea4ac257e589d25f8e22b859cafc303fc06057df9006229abebd7d707020df45dd52998ce217b494c85eeafbb086c018532980524ca2bedc3cb07ed5f661d397acafaf) (ReplayFast.packedGroup 6 0x3e49ad57d18de61fa441b84172fa25e2265fc769197d64b60bd92cc997f32fc1aa83453257169491059298f4604dabb2c575225532fec8d8cbf068a2a1c67386ed070a628c45988b9106e200cbbd86192886336ca318ce10d025d94c93c66f324b1da435b5923b0fe4f8ac90c3952249647ea3698a2b23b117c26b8496b237062c2bd88a531d564662b888a4b22f0b7c13d97d906ea4e840cf5915817e5ebc14083748f6f009403f813e8d3b1a74ba0476f875e09f20cbc76f0f6e065ac89c66f2f721b94955989aa5a309ec96858cfa52a0e2410998cf1165644626b8685270d536613d94d8b21f13aca054887910e22b2c86c5db10da531294fc66508be135cc0086852d3e02ac94f590b88ae191ac43c5752a9158861249620adff1994b7f48878e6e221a1ecc38107b1603e338980eaf8709fcbe14007812a001ab9cc0eb2e7159b6038966cb04b19b4c4346fb8b9a60922eec6fb0bb9642637b9444b0ef19bcc3b53058df64c12aaec6652ab959260269648b20f4b0c045804d0995594e024965299770ce465d48a98df222a222ac24f08a9641633786b6b20718b4a214c5598e232242028c54b2031124271585f8e3a617ac7fd66924fe61dac7ec4d7098917ce8f085f2b1f7081c12258f9a65a220ac1dc813106e60eac7bc3e1116163d631685f0b1e701fc27148b189a222c29cfc8630b79217e42f939eab2719b432e48a5ab262292afac10b2be9636639098d8b1e3373c2ba8dc0b1df0f241fc4dcb9b96052c5ba58ed8f42178ac75c6f10af65522b6fc1cf2dbd4a263878de1068a1bc494458e98d0a131ac43c681310d17b6340862d0bda120c35c569f8d72125c30c969eabcf227444d937724f2579aa4ec70128860fd430c949d0a5554f6342953ca76f05ac9db58e38e0a14ac29783f131c560ce3339832b1cf16b4b5157898de65e22c72c4450a65627ec4f98d6b1c704f404558e187ae14cac6fc63f0b39637634382bcac4307f4b108218b1b715ec0c558d9883215aac6bc67b262d635632686530d6d634e390868d0c2162960d28fbc8c271a0430943ed8ce24cac01883ed092d60ee378983a87ef19b438183f6b0fb13a4c5247f388be61f2199c7f30665634697d94c4b167047c0b158318d0260c2c52d8b30c7218f4c528738b19f1fa417958cd8d024cf2aacd58b031e5562acdc1d72b354c0e2e386792605632e32c8655310a1c7c1f495fcb193493485f832f2389631e16f831d022e59eaa8ac5c52a2a5312c62c41507a9630e027804d03c55db61a9976cb18315ac0bc97b6aa6722cc456889526ca54cac5fd66b02c562f60ac97b6b06319b4c1858bb8896138ac5cc263048562ce3998893112a22fc45995e6b15b19f444292a92641623639b8745118262b445f57bb89ae5eeac1dc4e7307561f634284d7308e26f424b585781860b0ac18c62d0d6d60b622c9830b04f036c0f555e7abce1ce2be9c3ed07a917f630d85fcadff186caae568f916e547aa1dd43b27b54cf6386857109ce20fc41b853d267a45d2aacd2fd2a9d546612f96fea9bb03dc06f54dba47249043939202a9571c7c37454538cf6625a834c34b0e1262827c9c043007e41a21fbd85707ed0a7e13982c9053d3d0e93c87d896f31e640664955808200fc18e4953a5f261e20aec17302b90efe1cd98a686530d141df428fa8a652aa0c5cb79071e0a3c0c587430ed213ec194859f12aa303c4a98af092ab2de416f8379051e25540c587430ed213ec194859f0e121bc43339445115a4d94bf2818930965ee47a18bc7173e0e5c33e949a9e87511445c880306f2623479fc39730592de619484fb0b3e062c3a18769247a2d8e5bc968e92ab0a3c27d83290b3e062c3a1876915be30044a9c0b11fc656ac8be428f83160ca43848d6f293e35e20c5cb630316384c39b828f06f20ca437884fb0b3e1da47168f93288a22d445988ad0fba4d94bf2895319ae0d2cc138d3692a706241bc82df18222bcc1ec818f19025ee45c6418b851e0de45b183290de213ec2cf818b06aa326c79f8f4312a613a44aa88bca5270e441dd495590ae216caac88b72889254e3788e1119963494a22982711651ee6164951883170de437897d303165374607418b86f20ca4be986f10cd6062c0c497e529b6216442d889d104a22dcc3e8af11a6a02c4aa495830a061ee20c5c379065213ec16f859f0de25614c46818b07220e4c1ca9845143e2cb432a82810162621405f858b18d215c47ef418b8de20de419484fb05be5614c4683450b3e4a4c378837905be5614c4695cf060a5fccb1d818b059244720c5c2df18fe25544a98a1f031645341d58b2cb11b34d461b8a930162602abe9c2df0de238446008adf288a02c445b980b0f7631d4ac28189035522262e38679045a2222147c32909f6167c147835519365f548ff5293a44248143ab921e851f13ec194859f051e1da4716923d07063042147d293051e5a3ec468c0ea5272de4147cb63065213ec94982df30c20a3c2cf98b2851f13a416f86f106720d1469a8c370cce1ce445a88b3115a21bc3ee881326ca5a3cbf28d2f03121c0c1ba8317178e09c4106838305920a3a949c2df16c61bc47098e1130c2199c63a87391172200c692834530f230025b1c3291af62d8c9494c458d0662125b1c3291ade1bc45ed8d79295e22cc45688b9106e))))) (q (q (q (ReplayFast.packedGroup 6 0x55ac60245bf8b7e03140ca86db18ee2e04c30984f06f253446f845bf832a1c1436d81b118ee6184ac285a303e60de4c2083951a5111c60ca87051ba5065614780c50cc21ccc2e28705032a116423885bf298a22d49078bf08b7f0654062828f0cc21baca1d4471832a0a3c06286610e0a1bac36d943b08b23184ac294c5031253ba0cac5bf032a1c1406287030c522e245b994df16ae5eec2d584708c531b54b5a85bf832a1c140628683051e36446d78b65298a22dc3bb98852b0e3672238d46116f506560ca8705018a11c46c8943518c255ac5f84471832a03142388195018a0a3c38187050dd60ea433085bf17ce16acbdd94c5115a4d9445e8bdc8b7f0e0c39d88ad26ca22f42df85ab2f7655ac62345bfaad6314a238d76f08e1065606286eb0db606543149559295e14d4456886326ca553c0c495850b7d18a60ca80c5181a51845fe41958e0a2fc43828d91018a1bac36b862907320e0c6308195105709ec8eb4629818a1c1437586d70c5236441c18195263a19bc22f989b18c118a606295590e0a162c31483a915de168c4428ad88c530314aac853510c616fe5779587159111c65f39559157d0b76a2893da832b3724a968d5e818b38742388e3b0e0a37a41478703018a38a40ca93cf1b06197c6dd85ab2f7506565c78e1d08e238ec4358c8d0c521c146f4828f0e061b642b682dd032a36ea16ecde90b565eecc2a8d830b3e26f462f41958db21b5406593db10b2217441487bd291103165c7886b191a18a43828de91426283c14786eb1c0a351c714814b0e3613a439b85c50ade54349e7883d108a20fc996883511261ef443293db2a9e220c6e2811305ba06ec2df819508b60f7c3b580c5105613525c7c62908e238ec34187051bd22e5471483ab310a168c702858b110b15bc922486b8c5211c471d87050db61b54ac298612a9a33741bc85a3308118a62388e3b0d061c146f486d507221d9c7148629072a351a314cb950b6216bc70e8e051b7615bc32f44718c523234238839f1a8d11c660e84711b7622145ca8e1d0c5232346e88735051e1714332982d17dd11c6375828f141e284c3828de91ba238744428b9508e2360c3378629191a117c26b8c1d3272135c22f86850cde0a3c38187050dd61b5c1eb89bd098e3c7435c8619074621acc0848859c3a0a3c3828de91ba218a4646867d1bbe36ec5c787032f760a3c3828de91ba218a4646867d1c3a377c6dd86d7171e475c13f828108be13a45088a150dd61b6c36c85ad1c5238142b78713262e22144608189102620fc6e2850726ae14f41eb8129028e1004093959e9bbf1cd42e284591bbe191c3328c1c9bbf116427488590b2d37661eb98769b8b139c6e2450989d20f842844dc58ade14125c7cd83051e1c146f48dd11426283c37584711c3918a65c78dd10e0a0a3c3758dc50c5238725f7c8c317dd18a66f48d831426283c238c45709d2198c1f087350b8a5a2c45e93cf10b2215c43788250c8e204c982847508e219d42848255086e03c40b786289b8b09ec3828de90dae475c6dd8e1d0cf611646e24dd1971e19043228e1d0e0a37a46e2c4e91a8e1c54a3f93169b1f0e5c6944c838e8e347a62fc3e124a92fbe9588d46971f0e5c6a34ac9aad631ba254c4a91179254e982886d0e75229639985c5305a22d4a62453f8cc25ada147c7030a7e34ec381853f114a0a3c1c28af4851f1c14381853f1bbe1b541478953115a22e49b2880315922e3cc298bef072a0ef464183a903e6168cc0e4bef8a7e1c0c4528393263a304a564d6b51c2a4f6c6da428f8e0614fc45286eb1c6660d438a83970e0a1c0c29f8ddf0db61b5c9b292790e8e4c5c641863f0cf609ec6da91d71afa3854be3828f03125ee45c74953914a1bac39e453f8e06656438286eb114a14fc62f8d0f068a2fbc369c953295d14fe382870332b2343c6e8870332b21c1429f8b71114a1b4c6f1955b118e200cc158ac88da71b6c382870332b21b4c6e288ad26ca363a6e2c70332b21c1445286eb295e2fba6c7c5990b3613ac22c8dc5286a363a369c1892b0918e6401982a8a7f1c3ccac88a50e661c0c38286eb0daa5e8c6f18691075a613c3b38dc50b6213ac6ec8d8f0aea502cb5b885710b618e441f88370a7e1b4abd1d7d906f20d141cb97a317de0ee433482c526664c546c7595ba8464cf44605959b2b2062ac5ed56131ce62f4c6c59598af6229438186eb0b822194431883726ee5524c518a94ad5b1a2cb5657e5afca4bf4c84582b868a60aa352c6a50cb9552e42c88292a95655e1c294d0a9fb53f41829208b2ab19bcc4d5289868a5e8c1dd4e31916e1ddc6f0c57b0b8112a6a1b84a8914b1c0c71887051bc2062c69e8de10af622949445953afea4c9ab83c67b0e892216b838884b2a35dec68a594f868a345246cc28308e918a646c8628a9ab0e74a6a568b917a5a2c2ee54a58dee15ec38494a4a7731a149dc5567a632559c3a4885b329b1b2ca0e594b90c621849969279283a1b2c3a459498e025f42ca3c18f21995dae225976ab28b4beca57594388ae5ecac2ec34b0de61caa2dec5bd08026172ca0c575250164fe22c867b2f6564f63848744b27723143bb92a6b273168c24b59378b364aa443959358ed21af2c99c25f040e0a8c11e539d84924e72b1ec7ad0f9e58f2c98c08f019964be2228043009a) (ReplayFast.packedGroup 6 0x7fca6f86191b2a5584a1e8dcc84eb188c30d862105d236045058a071bce0f84274866132125f9445a88b304ea21bc41288130e4a474cac185090a0a044c078816f2831283e14780c50c36065470d8b9b0b7e07fc5c78619032a03141478a0f2ac220e46f94a0f97362e3c2df81ff032a283c6d44b9b832a1c146eb45bf851e2e3c33080c50c3618640ca87050b7e375c70d8681173659ba5f7c59b031e2b3a452c65b092d16fe382828f018a065430c8b8f114a186c6f386810ed219bc35a8ddd099e16fc2e148a5851e2e3c062861b032a2fbc34286810d0e36e46458661114a09cc60d4bef818a18645c7828f298a2e6e45b87770ed219bc35a8b9b03152f9e41e946d31d52f861a2918e97bf47ac2eb918897ab5ee45f9920f18c92e3e3b480c50e0a06546f698db03160a3c30d8e390d0218647108b8f1b7e4f6c9e7936503fe218433786b51737133ca184b8faac2644470494911b0d2d0607c82ab31211ed60df87b4941f03141478661298a22d441298f70315169ea67883c88eb038c80741ff8e0a03140ff81951b0e3584c6d818b1ae61b5423a8b592d6a197c6a9447589d2511c557445399ee09de2e094e52a9107fe13b819503fe2d6c06286eb15625aec67c41ff83fe065413b80c50dd60e9c6258cf9068a1b4c5ef41ff8e0a065413b8d6308a62f7c23a8ab10b4e07fcac5838d2f5e22e49128fdb10060c3c8ca8287077911d613b819516b6065413b8bdf15621c140ca82771ac6562c45c8803018a60ac67c427784ee11d210ac215018922f636c86d50b565ab23e1c6190bbb1004c2f44758e0a11d46ab45bf90aa531223ac453018a0a3c38286eb0db611d41d48c4119d60d143698bd488eb2f54a6288ad11724d9440183110312561462092771541114e0ca828f0e0a1b541c882771ac61a24a6288ad26ca114c5a896b5310a35346aa990f1aad114e6ab8311031e2a82188c5990b3613ac22c8d552ede353213bc0c5051e0856a6288b70eee37840c541ff8db60a3c0ca8bdf298a22d43ee86610e0a5ee41bb8371189609c41bc83110b4e2ac4164876920fe43b40d082908127209443786610b8a0f842299833260a177423a81ff0b7e188c04982150f8609da2fec8b5116621dc41b85fd0646518a41cc57107c2642441c94d68bf7186c2fd486d872e572cbbd482b90da6422314c39728a5065606288bd051e1c240ca867b31a21d120cac8bd051e53140628709117a22b493c87450cfa190445a87dd10de283c314828f0e0a1bac0ca8c4d105619bc1c185a3253d065645e88ad26ca283c31481950e0a1b6c36b97b904f6062499291d71b15283e06288bd294a062a45ec0c50dd62e3c5078b8f018a18a436b86d5168230f45cd8d430d1a19bc45e8d2132b6341422f989a917b031436c8195171e2e6c6a187090e0a22f45f04b9b971e0314384828f0dd6186c3bd88c1106e2e6a5a0cb8f018a1c2414786eb077e230441b8b411a86186c5cdd8db0e512d060628709077e22fc99688c1106e2e3c0ca86eb0db21b542fb8b4117361ca430c956117c334145098d2a973715b4c738d0527b634aa5c7c0c50e121c145c78749072e34525c7c6290cde03143848743051e1c1436d86d70daa230445f88c70fde4cb44018b8f0c32186c6f286812786649c11482c504be3454c998397068a197419883b91baa114436883790b3a0624b774b8f918220dc06287050dd665425a0cd43319a3482564d3652941284e9ed92a92e0d18a650986290e0a34540628a130c520a3c67b8d2b31b64f3a509c0c50c520654384828f0e0a1b6c5098ac919d65e7c98c8189077e5ee46184ac9942618a43828d0a942703143148709293e33bc0628709293e0a3c3309909116a22b441292790e8a18fc5e29397152118a6062862914260314384828f0e0a1bac36a8397068a560446088bf0fde20dc996977b28c618646f293c304520cc43688d61283a3752509c0c50dd6283ec6d8a3a8c530a3c37586610e120e5ca9d4195818a18a40c58194866f1d241ce839714450656382819516ea284c46088bf0fde20dc9968d150e0a2dd41ce80c50e120a3c37586d5068a5deca3186191bca4f0c1148331066e1b446e595611b26502c6ea4195818a1c2414786eb0cc2283ca9d8397032920ae36b8be110562e6a509d4b90189236607f934e8c53236431480c50e121d0c38286eb141e0e743a488c1118a231c41b8777100634542e183452ef6133cbee8619058a64d2507c0c50e120a3c37586612d79236606287090af65354314c0c50e120a3c38286eb0c520e5c51d857b16ea1984a9d462996960314a5281958e0a2d02062c1950e0a03145098a0e818b0314314828f298a22b493c847111b1284e0628629051e53144569365032a1c1436d8a13074e5ee43b481890b46553c6c7924c94270314314828f298a22b493c8471110a30ea507c76930f523663828d12917b16b4c5e48858736555a435d2fb0e9520f6330966e8c53031438281951bd60a3c330966f032a18a46c2866f0e0a37ac4569365107a0f5c70f93db1b7a135c22f9938907b065437587051bd6031445a886f051e19842ec8619115a4d943148d850ed264446de93db1c3d18a638281951bd60314a6f8e1e8b7f191446c4471872e21ca0cac1951c1e11c406281950d0616fc3148b81310a2b94cab8df08c53)) (q (ReplayFast.packedGroup 6 0x1b04b394305860a383a282c0c5063a0c6413394ea860b14147158c0d15de0e04182836d06c60eac1d48b8903e631f476982c9222257b4aef8fad200602c40658d7723ae36ba182ce2915de14147158189181a169c2b48881115a4d942cc83050b3613ac22c98808b4f303433483812d0a1c7c8178df88a7b09cc16488888a0b0f6c28288bf265a06249928e288a0b21cc69943dfa4f24d9427598df26410f6e69983971c560f6c63e83951712383c60683df19a60b7cac281891c52613c6fc84eb110222b49b2990f2fc636bc9b58d7687bf0f7c273c2e9071d114e33b877487bf0f6c63e827b072230341b997ad1a660d54669833b072e0dec715936719ba448a1edc3931a650c861f785a08617199ca3e4305831e166c2cc845909d636bcbb78df8851f0e54952427783e6448a10ac099006107fea65859a832b0314020803f0635064e062807b008200fc03c97be8293031418b830b0639043e31686150be61842062c2e90dd60a3c062827703fe1c342738571032a1cdc0a48661298a545445a88b3115a21bc409883f106e4d9431085050a0e1cb439493db07b6043c0b6861b032614f49c684090642590c0a64193a7b6139c29e954f0812063cb62414985d21bac14780c504ee07fc0ca818b060a15c4273870d08a60854a2385c110ca61a441d8813107e20dc0c981490a0a141caf5872907b60f7c099861b2de9085610a8b4a88a707fc13b80c50ae21bacc8c9548860b15c432f4195832a0c1434480c503fe09dc36a818b267a2194ac34305818a07fc13b8571051e062c18285a71c310c1613b80c503fe062c147861b0b7d085610a80c503fe062c0ca86d52d6a09dc0ff80c5060a6464c7543059a0a0c1413b81ff018a15c414786eb0622350a182c6d5018a09dc0ff98cd10ca15c42e04277851e03140ff818b060a09da194c45f31f909de13b8d2b032a07fc19480c50316636c13b87f3051e1c0c38286eb0cbe4f3c22997bb1a091fce2d58d050cbe34aa13bc329032a1b5413b85af269909de14780c503fe09dc0c587f30e1e186c42f978c8fe703140ff818b0fe620f45b398eb113a2b046d3932d2aa120f606281ff31b6062c13b81950dd620f44388b8330ce63aa438c70f11464f6c4388857080220dca3a985e914763ac1a288a710065f741648c06907b197c70c47f3818a07fcc6d832904ee0a540ca828f0e061c142d588bd2f7635fc9e78e188653085406281ff1a4209dc0ca87050316636c2c598eb068a0e4c4538803065220f41d58b7d0fe65f7241ec7f323c90ca66908277018a0a3c194819503fe062cc7588a310ee5e3470188a710060e4c1a286db0daa0b1435797dd07724f0c5be837932660eac1b74329818a348413b8295032a0a3c38187050daa0d1419486190c36380cc2f93c3137a47843f98bdf04be5fd416996cf020644ca3f9c2c917fd0ca60ca80c503fe34841a28277072653f41d586d50dd60a3c9c0977b1146229c4378803260a35ac19482c527ce16d213bc277042b0a3c10a81fe860b38c441e427783fe03143758305187a062cc6d8276860b03140ff98db032a1c1436d86d52b0a0ea4aa698610312337418287f30b1634841a2912a8fe7636c0c5984f30d234ac5c18345324118861ef86210bb118e634193868bf7186c44b43118e1a101433b85fa861f18e445c4283a95e4be49c941ff832a0314147870503fe1fcc34185a30506297c62d838527c622b445b93650eee297c62e94a918b262140f98b2722f2063c2d5859b08b23132141c7050b4603140ff8195051e1bac36d86d70daa5534c30958506f20c14187818919ba4f8c45a88ad116e4d943bb87bb06222b146e78beb03ea17042e19841225a43f40d58d57099e0ed4393828330250c461d4979f0b360c4422899548fe707fc0ca80c5051e1c0c38286d50d06168c3f98ac51b9e0e149f188b70eee254c5b68399263a2faa4a9d885295237023f9c6830cc21714a6288b5115a22dc9b287770fe6254cb5a98851566643c561495383e628a41cc827584ea45323f9c6830e660e144a981f30fe60e640c7984121951fce3ee873322fa2c4413982c907b260b488e8b5116ba1aa43f94953ad6a62144a98273305a3624a548d8c92a72fb4a548be883ff1c144a981ff18c5254e0ca8705018a1b6c36a954d30c2561418285a319ba653c89641ff832a1c140628d15068a0e4c2d181ff075607cc13ad59722f907fe902986b2299065613a8705032a2b3c6f681ff018a0a3c375838527c622cc41b977b1a2d236638692e090e3032caa593da8b7f45d4a7295868a131984ae094c484eb0314c6d8509051e1984b3781ff116a21bc37588b3102620dc39885db0bb20f5c39486cb0e1e141c106833902520c541bc82750ed216fc0ca8d072d0e34b241ac6550cde026ca1296fc8b7f1b5c8eb85bf30ed20ae04d94248a1306540628d4b1c4207fc14786eb31b613a44388d870dae1da4aa4889d265a14249ed8dbf0e4b475c2dfd3e7322209ec46c450989d24cb441a93db0a0a37646df43e190564c1213ac28f0cc207fc0ca86eb12a633e20ffc1950e0a1bac14780c5171e283c2df827503fe5e7c375828f018a06545c78a0f0e0a16fc13a81ff29be1714399866108ae531445a88ad26ca0f845f78b770db606245ea43e1851e16fc3758705018a06545c78a0f04ea) (q (ReplayFast.packedGroup 6 0x1b5cbdc8b991d320c6c95b8221057a0204042966903de4f6274cc30d2a523a64b348de701ee21fa74cc6510cb2173c2e982bd0482020404281ef1d6e3a0674d81b31ccd3726328864b0d6d088e6438223074e28340f9833b1d9d088e1118189056f19643728376844719643288c87280628342e78223074e0aec15f8ec3256e38bc6e4422385d219643288c87280628342e785d3044640b415b82bd04820214966833b1d7d0ade7178ec3056e3a62717c03f0ba6174404f81170061088e1748c87183617342e98e2f1d0202141118ea89c5f283432886590b9e0afc15e92b71c5d3a0632c8651190e500c60d8a0d1d023aec7744e818b9e056c7408041256e4c8c04f8e989dd30ba432886590b9a173c2e9802501be020412082231c5e0aea75dcc871836194432c85cf01ae3aa495b82bb03de0d8c75b4ea998362834740cdc91c5f0d8c7404c8b8ca2196415d8e2b1ed5321e4b08c87068a323a643cba70b9a321c2e78c8a997f32fc6724e2b8b9e174c1318240983738bc5068f330676283460d8f33068a339260dc6e50cb20dd47998e2b0b9e1b5c0ca831706323a5c95b8c1a9c57013c0288e2a9c5f38bcbeb4e9f9d3e3acc2fc8ea89d333aec74c83271d7d38be36b8a0d0dca0c5c2e685d31c5e38e603982209c5f1b9432c8375141a1b940ca86591c5e0dbc74b83ae9c5f283437281950dae0c6408b9323013e173c18b92b70ca219646b982bc9c1f3b3c7f58eca983754a4715496192c2173c14a8c1b068a383a60dc5cf0b9a08b47178e390dea1b4c60d496192c20a542e785d3048a3b2c52cd7f525e5258614a85cf1dd225841168a091dfe3a5c1d78ed51e3e296414c8e709dff0a5450686590dca0ddc1d78eff1e320c9c75081c71d993bfe2e7822d0592306a774c5cf0ba60a541228f09075e173c2e98295048a3b2c0e78f129c6f1e0c03794209c573a9c1938f069c1f38dc6a4822d191d2be657c8ed8941b2834b6b87691c1e38ac1ad4e858b9a17448094af99d9617e47714971860225c2506caf91d0a57843b48a0c9d0b5b5c328864b04d664926f1c5cf0ba65b0a506ca0d1dfe37aa6c8cf6f0bae3bca506d6d70c96194435b8d730d6a041c13595dd141a17346c881851dd227f26c8c6e30dae14c46c84d939dee140c7424af9941a364cae785cd0b9e2be41c0963b1da536462e685cf1b22378a785c18506b602242ca4eff830a5b5c328864b2d9e1ada77cce972f712836b6b87691f3125864cd8a0d045a2582778c30313ed3ba67cc8f750bae3bfa773cd8b1dc53a5e0cd819d264536266c48f269d1707641ba4e3383964ae2599cc3f072a2cca718c6590dca174c2e8895f12c24c7c1bb4e2b83023b92714c0ff1c435d4c95d4cdb84de336a70dc26d0ee9364e2e685cf1b26305a70ad2f31dc9383e32885cd0ba20224135992707f137b62e685cf04de37b26fcca6307f137b622386349bd73e3474b4c8b8cca32446458c8f07065c8c6f4d46d28c5379e7228ecd050e3b226f2c5d30ba201dcc264de184c608fa6efd3d71d05376603d807705a5374604180810ee9373612982571dd1372e1eb85309b933bc479a82ef1d1536fe24383f89b7b0e0cc054db98b9e17442a7841e9b5f3b9c2eb8f0a9b53147c6bb4da782ea07ba6cac6190c961944c924d93983e186c60d4d919bce186c6f54d8fa7964f8a6c5d60b1d91362674385031e41361e131933a9b031b7437186e50dae071c0e094149aef11143ea4aff8dca1b5c18d85cd0b9e3e6477f8f491d2e0bbc57f4d738b9a174caf14d639df2175c7b84d618cae1b8c2e6864b0ba21b5c2218445093a14bc1fe4d579de63df42eb8f6e9aa70474b7b4d4d8c363e6268bc2ed05de4642670cd1704ed336e225877495ff339466d861b19c12be65818af90c362bfa699c64f0caa1ada68bc18b1bb9341e224859499f311249c74ceb8dda56ba669d0fd223a0a1c7db4c7d831609da632c6692e451f6e3ed87e098bf0e3c1b84c538c92581a4d9c18b136531361c4838d11ad310638486f131b62b24b604c0db1b61cb243ac89110ea225a603c4eb29612fce931925f094a40f25f7c07100ea2fbc2c94be989a22fa25f7c71f2e9615aa5f4d39f17bf4cb49bb941d0d8a51125eac68500a6013422f939497371c2c93e4b8f8cf664f25c4c07100ea164a344c6890e3a1f425bbc6850c9a12bc35a49238082248a5aec715072e4f225a8c3830cd20e6cad998a68ad7013c029856a95df1b849764a5f8696607a3f5c6f92b2a1facc514a0fa89a033a505c0ff020e592a503c22930ad254eaed963a917b116444193b508a5228ea8191b8911319a41c6873a90e34ddca8f485fa882166a41ec0dd28de548241dc701301d133627597e888cf10f420f44538e2e114a06cc46701b213323f9c5c50cc24ce49f147758b9e173431a47058e3e6304c2a47038c2e18441e7978a8cbf03148f0823d04c20c5a1edc26904410c16172827f06ed09de13b83db074e0c14bdc82df0c4309ec30ac38f06e517ceba094248b7f22fc9bb888087b731f47148c0d07b64c7213bcd3304ee17cc669427784ee2e2418282df2b0a38a463e956b181909de0f98b8907b609dc57787690b7e55022f9c355067607cc5c4830515de430c2dfc18f1c1d09de6998305181a533416f8cd306aa0dec19d82768b4f19f49c982830ff6) (ReplayFast.packedGroup 6 0x83e32b84010ca2030c26784c71d86237c021864b281e3c7c107849d1e25083e76184010cae194406184cf098e237c021940f1e3e2acc36e86e30dae1b94a0a8a43021203b40229025041e395c7c481750b9a174c0e482b12a02040c1108f27050e3bda107c4fb19b2290c2e68abb0ba63a4cb998247041e088477d4ab38dba030c37186d711be1b94021941502ea1f546bb8ab301060ac42b08ab51f1215c455f4f1f88021b7437185cd0ba236a408a8567156a3c7c29287d507fa2acc55c936108d615bc0d895f91cad3c7e7c3853b1d5d3c4e37185cd0ba21b5c1fe83f9088a14ba77fc61b157d37963ab85b89b6b098c15e44119d8610446f28db51dfe3b7a784c6610dea4d1a77fc5cd0ba212441fc8083018136d675b80450186194432b85cd0ba2391401a8ddf01d206946d48edf1da63b747428f130a4a3bc49738edb098e3b641fe979b1d9e12942358ee302e21c9c6da4de588223b0c77f8f091bca14943ea80832dc1379676180c30cae196405480430dba1b8c37286d71e3e049ca0a8de51e5b01c40fc4f1f8186010c0278f091e3e196437295a91b020dda78fcf13204a1b74371856119b2159a789ce850086194432b86e30dca17342e7805325ea49fc4de940f099214942ad81269e133664b1986570b9a192c2e883f9093a04149fa86e30faa1b5c297864b0cae17342e883f91c6212726ccc0430dc617342e88087010a01c403f81830faa36641fc4eff9d8636fe07e85cd0ba236fc248962d07f136fe07e93f501fa56ac0fc80430dc6021c04280710faa3666c7186e30dae0fc4297817b2eaa04fa6b0c5cd0ba2110c6df44119dfe104478f8d611d863c4c7c74d619d86195c37185cd0c96174436b8d991ac21f541fc852f276212726ccc0c31d86194432b85cf1d0a132497a8d991b373e0c2528f7a9b333b0c81285cf25ea1b8c36e85611e420b6c2e68d991b363c2476190250dc61b742e792f50ac217346cc8d9f0a131bd42844f2182ea55ba78fc4111dc13c4e2e685d101321244a7b9790842b013c08e82149b6f3a1476f44119dfe3b0c37186d70822110c74287d50a5e3b7c0e19674882333747618411204a3b7a208cedb01da3bfc74180c31d86194432b86e30b9a173c2e886d71dba05bc6db84a3098e10ec93f89bd07f214dc2ad85ab14c63a6c1118e450216069c0478ed306c63b549dd81b908213c2630d8d9c9bf31b8c2e685d10dae111c6fc979a9b6f173c76192f51db23b7477f85cd0ba23b7c78483f908d63b6c25284351d0605bc0768037008a17342e78db72736091c31a4db79db6129421a80ed008a3b8c76d86510c961ae49cd8d7304aa3b226dac5cd0b9e36dc6da861d27353c262d283f10b453bfe76181171dfe14947848f131dbe045c77f85250cae173432585d102f6070c78f83f9257a127278fc17b038653d2789c1171dfe14947c74f09822e3bfc2928f8f1dbe3c1e0bd81c3285d3bfe3ea808702813be60de81f09ddf1b74371804f00a6159a4a3c32f128d3ba602695309daf05fcbab4ec7822a4c8a554c5cd0b9e2aa2761ced71ee63afe32c86e519ba07cc75dc1cf06ed3aa6245964c9d33541c0fc4e7d8892589a718c17b2b8938be0268e2e88cf173c2e884669c570714bb34e15838207ca10ac5d30ba200f410a4d9584be0aac99d4d4b8a96164a6a2c1051b4d02ce04780b29a7f0ab4b974cd9839207ca65fc1772d9d321e0e48160984307bc0e583769667072c9934aff812e5092506c3971289258637e86f91829088e111839112c21964372899b871e0dba4b0c96104460e4c4cd8223072238c4599499b84460e4432886590b9e266c95b8d730575266e50686e50dae0c6c11183910ca219644cd8051183e0afc71783769337283437286d70636088c1c886510cb20aec161804d15fd26661978ea2932b196466c49619a96088c1c886510cb2266460f8995187e0b0c4cd8a0d17a235cc1c18c210b9a34fc50686e50dae0c5c4b04c219ae61b9436b8cbf0dca2bfe71793c49333173c6a285cd1a7e088c506899918423d1c1da8f2c9333088c1c886510cb238ac15d8c3f132b265c4cd822307221964372839906ee3a5c5a6434f891656aa111ca0d04461da457f8c871dca173c6a289951332173469f86510dca192c36b8d4b1b92198437a86191c563db47a48f1727c63cbc12b88b5116621bc41b85db0bb208346a497c90e160d3c1a587290d760c6cb8c8431020a05ec3bf81ef01d6072c73e4d4d839607ba57fc22315fe352a643c769190e386c0438e14990f1da411185cf1a8a173469f8d4d1a91308630d8d4895ff0e1454e49619dde3282111c7690446307c6b98961141a321c7a48aff1e2e0d1401f83271842323a65fc31b071d322e32b864b2a36126cba99424990f1da41118c1f1ae6258450686e50dae386c03e8f491e2e0d14be48327191e0c6c610ceb5183654a260fc5cf0ba6097c1204c1b9d7601443288659074e4e6475d42239836088c65f8c871b2a322c1b186590ca2500c3728a0d1d523aec6108379183e1c3c376834530de1caa60fca0d0dca17342e986d716062e5c60f8e1f1d32063c18d83db1d8d3aee3728ef89d5306544c04c218446339c50c86590ca2321ca018c1b0b9e174c61083631d2e0aec15f8ed5048203dca7f4c2198422c1450686510cb21b942e685cf0ba6)))) (q (q (ReplayFast.packedGroup 6 0x195c32580f7137a298420890250306127442581f688233b0c10787a514c21abc2e686190dba1b8c2e98df907b62aeca8081c5039a159420888c895773b0c223877491930b6c72d88c91e560a1c77d4a6181ee1964372817b1c5e30824dec6ad041d23265fc850917fd1e9610780c31d86399c4de86af1bda36dc76180c31cce29844de84470eea3b3c76682571db603cc741816d006e17442e6979b09f6111c1fc804d0086195c32585d304c609a47658ec91192012455d8edd204a127404b8031021204dc3d187a527225c6496a83271b723a6a55dc0491d9a03cc74180370ada10d46fc8abb273929862e885cd137a34fcbcd49bd9b6e352c5308edb0b9a17444de80f11c8a5b5476f49bd9ac23b246ca8ecb03fa03e45308da91dba3b8c76d843704aa00e402680430ba617444de8e45012e00c408481151d3605acb2983272da23b3a4dececb00923b8c76d84371d92095401c85cd0ba2366c3bf87d31b4e3b3c6a980ab1d963b8c12a86570b9a192c24e8525137a5b9457c95fb1d35369e77184371d92095476580490072366c3bf87d303fa09ac972843b1db2595c14a82d29b3736a476e817102d63b3c74d826b25ca366c1f896e49b3717342e88d5387fa34fe2928ede94c33b8c76d84371d06298472280f11a9634fc0b6816f1d9e64bc76e4d3f9ac23b246ca8ecb03fa012477182550072010c2e685d10efa1e2c3cf8d3f1d6e5dc46cd96029a7f365476580f9009a174c2e8809f1aa600c474d81092ca60cbc69f8ed49b3713ec23583fc9b331b8c37295ed024d2986530975a9ac336dc6b98d4b8ca2192c35c4abd84de4b9255dc5cd0ba60f6c6f3420f9d862aec10780d295773b0c7428f9494d7195c3258a6a9097174c2e8804d012e00c437186e5038a06fc093420f888e083a208c0f70dba1b8c2e7927f0aca07146d3420f8ca2192c55d40d38ca2192c35a40c39d86104406980c31d86083cb7487d4841f3b0c107884a9577386c35d484b909607ca52ec6dd0dc61b9436b806f01fa5052425c6590dca173c25192f51b36070c75d47a19f0a12947be420f9d8638c47428105041d1e260b395f4841f1b8c36b93f50a5d030e2e784a325ea010c36e86e30b9a174476c84a51db63b842218e851ac21f541fc8e4509f611ac01a80e902ae1e343d0884b041e36a476e842b01863a6c2b3853b2c2a05ac56b82470b0e187c3ba8ee28187030c0278115281e074ca94420f89f61b8c36b8e830a5e178c74d81791a95034e2088ec301a6083c76c87890b9a174421d83f9137a173c93f92f50186194432b84c90ab63a6c52e8a6189223b7a52ec46b09f6195c3258e45093a055c292878d31da3a0a3c4ced90b9e4bd42598ee0841f3b0c2e685d1041e110c74281051ac20fe423587891ca6378cafc47898b9a174422183f90b9e135c97a420f81863b0c02186dd0ca2195c37186e50b9e1b5c5308a5d00a64bd493f820f09921fc42ad8df90f11297632b86510186131c2e68ec314c2111c2e786350186194432c826d04c63c8c78682bd05322972530c0c30ca2195c2e685cf14c2083c2638abb1ef9298606186510cae29842638f7d0b9a173c55d4a6180861b7432886570dc61b942e685cf0ba21b5c02992f5087649fc4de84c907f21fc42ad8a630f133374a0a420f8ca2195c2e792f5099249fc2d685cd0ba210ec1fc89bd0c9614945308e9281a710440618ec30ca2195c2e685cf0802083c3c480d31b32131c7c28abb957a3bfc55d4d998dc617342e886d708863a1408287d507f211ac6cc95f9036236d4c32852e9b6b05ec6cc85cd0ba2110c1fc846b2bf206c4a174d999ac23a1472c4ab3820a06dc0d98e512d363902069c40101a603a40758d991ac21ac472540d38b9a174422383f908d61004559878d0f2e055c6cc8e85020a35843588e4b1b6a034c6f1c1b11d2536d614a82991b0e39226ccc5cd0ba2111c1fc80c30ca2195c6cc4ab38b9a174422383f908d6100406186510cae2acc0d895f91bc636662638e550922366446f972b04da098c6da8f2505323c3a6f1cd610d5a397a559c40101862acc6f18ef7011e36d474281051d253bde06184011bc62acc2e685d1088e0fe423585cf01a21e543c580b51b6a04140fb80850c693a4e6cc81f09b6b17342e8844707f2194432b8659098e395424888df1b3229746da972a9bc7111c70d4ab3888e0a546c38ab31e1e0a6470d8f2495670a546c38d610d622acc01a8e490532392a559cab3020a0a546c380451e0236fc7818257100a61947884dbf820a4ae2559c105008a0a643588ab325723c62559c24d100a61947934805885657ba3c4c5cd0ba23b6c2218e851ac21f541fc8e4508d600d404780e9016a57e43c6878903621e4c0688295100a361c76582990d623b32402c7a1100a13ec0228ee3085a2acc76e8da91d06178c74d8dbf1d9e05b412d87809b7f378c771842d08022be420685372d512ace21680450dc61b5c2b695f30a5e3b3cb698ec904aa5854a948e9a841f100420880c30ca2195c26784c7041e10042e68abb156618642848ac09567173c55e86510c962be460f86b8841f3b0c6df820e8ac31244b7483f8841f3b0c20886570802194406184cf098e083c559902519ba1b7437185611e420b6c55a4d778a4a5c12559c5cd0cae192c2e8849d1b320fe404197831f1d) (q (ReplayFast.packedGroup 6 0x67c1bb4b71a18e56648484abba0ae60fc86549c1a7f245ea0c9c9c118422aecaa693670dc2064c1c74abb84f60ea45b886910032005c00d807b00fa1d4455d82c3057e090481886a90d5e623c30784bb310a067a610c3a904f661125b8c69100f201dc03d807d1f2e1d9495a8abb05852d1e3308669126d2cce37696b295ff26444be833f14212aee00c959a938327044cb991b142d2ace16f819293a351b4398480780a2013432d86530585119e21d98ee87f3066c17397b8869f00d4022965483e306dcb7d41238102021496492ba80c756d4062975080ab0214044814502820314091401598fa2b1a007c015001e015475580ed2cd2398a02ac0151d36003c1a78eaf002b005407393f5001e018cb26848b2cd207c407392bb004a015400a80c307ae1b8c2e685d30dae14ac5b8965908ce07e40438085044240c43ba8abb1cee2ccc0758f1883e3003c031964d0916039c95d802500aa005406183d70dc617342e986d72bc61ac460f93f50a562dc4b2c846715762ccc7a040c99e5203ac73b4063802a039c0fc8063001e005401e81f318365fd2031c00f2cd25b9c73580ed1e49015600a80e72c75005600781f113a23adc08883f91d6e003c01e80e701860f5c2e685d300c6399c74080eb012a3b34af186b11d923b9c60f801500a6119c44f843d09662dc40f2935b1c1e2d1a00ac0c31db20f14771805500c200ec7658af903fa00543b688070f9a5cc4064823093a3003c55989d11db52ace00780ed01e6399c76680631c5e36624e8d3b31dbd1236259889e87f3003c012828d1dbd07c676d80ed01e6399c57f8ecc80c700f42e985d11dd1003e24680ef18722acc5b88467001e3c8c75080ef1e4e14ec0748e6b1d9a039c031817b03e20734795406381de03a47358ecd01ce030c1eb86e30dae14c47438d89158606840578ebd2e5206fc2519448801f2acc61c8b7108ce123407480e701860f5c2e685cf0d620fe40078c1f316a3a6c7338edd1dc63b2c57c8ed9065e14ec76a8dff055a362cb9796d31bbe2b5a007c3f9091a03a4073800f1b2a58ec733400f87f22acc3588c3916e2119c02f806300c2030c4e898b51dba3b2c57c8ed9078a14ec2059721103a003cb8b49d187f22acc3588c3916e2119c24680e901ce173c74d8e631d3e4ae40e682db1a390fe655986b118722dc4233848d01d2307c1fc8c2113a23b3a610cc1f0d622dc42338d731c622aea4e8c5cf1dba3b8c57c87271a810fe660f8e0f13a20fe43598eb5064e3c5a599cc211a1d0fe660f8e6d16660fe2610c0c307ae17341938f0d1e2a36bc29d87271c012dc636e86e31842159a4e8cc1f0d621b5c06183d70dc6021c0bd903f0a6235cc2338abb13a2343c5b88d111cf639cc29d8dc693a3030c1eb86e30dca173436b8ead1d6639fc74e8ea313a232ea5b8c6e301860f5c36b85311a1e34445b88f15064e3d1a5b8c5cd1b8e274416d814b039a2dc2688c0c30b9a364c28198db1d2a5b242eb8e009a1f3cf41938f1095771b8c06183d70dae14c42e685cf1a1e364c55d8f771a723e2a687c6e50dae0c6c2e685cf1a1e344464a8a5d1df92aee061850331b65b2468f4ab39872123407780e901e2039c06183d70dc61b9436b8edb1d5639d47928f7f1b2a3c3c5598f3b064e2aec0bd85311d1e35cc18d85031dea0bbc64a4abb8cb21b9455d81f69567196437281811c662acc0fb4c39891a30e40788edb01de29b47924d398bae34e261cc0e727ea30e24e8c0c307ae175c6d789d1064e3a7261cc48d01de3b34464c6b31dc912362468e531c8a232472d87f1039a38f40768e5508ce308621e903e9577072c559c1bf06ed2aa607381f89193123472985cf0ba2396c55484671192108a554c48d1ca6396c3f88e450b9e17449b0841d207e23262608e5501da38f2246ce5b1c8a123471e81cd03e512364648e411c8a039c07680eb1caa392c55481f90d62397471f86e50dae021c0c08183207e35cc726831b1cae12347234aa981d6392c722853b14da395a464ce41119214dc29d8e5b1cae2aa471e80ed1dae3952464c8c91caa396c0768e3d155339140738aa89193391406183c51c82017c0318abb1c7a03ac72586b11cba396c7838e4302222acc0a787af1036102c2fc88c8957739140738e5b155305ec0e681f094d754e44464a6183fa018c03087d30f8e1fdc119970d067e189a52ec0c307ae36442fc8dae913f173c2e8889e937b0f14203422f845e05324ccc5cf0ba6091c12096ca9193307c72447d58d5a3e5215ac26f05691e965548aac8c07013c763456180e61dd2284c53b1ea110467c596f91ef90fe678189991e69083e07b81f881871e94061820f0dba19443b481f3039607343b340c39d86030c3d2841107f239dc2e685d103e615840618ec30f4a14247308e3d034239940e18e7887f339dc74290250a12398402186e30b9a174436b96e90faa0fe427d8a63137a39c40f981b1119205d40c08e631cda0c9430148c98ca2192c0fc81030d7114260bd8e770a4a07e404187d488231e9476185cd0ba2111cbcd83f90822149453596e088233b0c061820f0f4a104446486af1cd637b473685cd0c32010c32886591bf226f473882bf1b0e39a414b8323187a142461c49bd83e6071c0e08d8114ba3cb2464d0251ced104676184470b9a17441fc87a50086) (ReplayFast.packedGroup 6 0xe2419f82d731150f860c983590a02024c37694af1172200c459883707061c2479f80410086263433685f12c8a186465d872a8127064c1ac85010dda0104021809307c224dc2f886190c5a24ec436892887c30d6433085c511a2064c28086ed0e121cd449483451566249c1bf82d731161cea049c8d103260d642808735052a19b433789371256642441c83e1116a22cc49886190c361fbc49d956131a624a449682290cf62d7404948fb872e2632468c53f125d0e2e1c588d08a03064c1ac853f13761bdc49e94af1172200c45987e907061cd403c807b131e0d6c38a8397312e2acc31e89751a220b5c17a83b9112a0b1428088fa86b3243c49e8359121e064c384892b121e14fc4978193007a010c49a9877142624b2487c90f156625f2487ca110a7e26fc03c807b05d20dec1ae838f06961bc40c98735007e010c79891fd20ca2644281850130c523ee01e80410086462c7e6828723950d6629f89bf08d601e403d8ab306b22bfc29f807900fa16542d48f9291e711bc90a453f91e614fc48789831566259419f807b00f20d644ce807900ee010449581f9042643ca29fc8f300f201dc01e807b0a7e238c49a835b03f2262405883451f55198e16b82f28bfb011ca25453f832614fc2fe8663135517f603c807d133a23cc29f85fd0b2615b437781930e1223ec394889d26ee51144f748fb8c32186cab089e88bfb1bbc0c9803f0086198c4d589ef288a301c45689c524f213bc29886d511f627a49a285fd131523ee03c80190832639ca434663a66a27ba29fc8f3032614fc33189b132762e3a331c53f0326267447986ef0e1200fc021866311f60e443a4994b118222fc3f4932d283a13944d089192aea26424d0c5310ada170248cc0c512f923ee0c988f30e12246447d8748923309ec0c98457133a23cc3778709007e010c46088bf106e4cb4a0e859b09ca06241bb86db05be14c42b68cbb0e5923ee29f8193072e2642331c19311e61c24331885b118a1d249f081928cc7234422b941d0b3613940c4818f11f60e9c48c453f933a064cbcf81890cc623cc38486ef2a760e44487827b06ee1b6c2d2853e9233036c03c803f008601f4bdc93150db614c497985930b5a07a2479c99d121e064c13b89a514221bd4a6288b5115a21bc9b29279127a23cc26889af13be50f4992877b139e06244ff9561131e1864aad955d123260dc4ba48f383261d0c3b4890f127a269401e8041134223cc7e149a1921e267413b893d14222694a6288b70eee22b49b2821312ea03144ef8d3f283923ce05888f2933b267448089f4933b240448789a313f224dc0c9950f115a22e493c8803133a0b141c1898d072e0d141dc499d83262e3c4d68193131a556c98a8912921f064c3a18769032601041e38079008601ec487899d134227e44c8835b17c126860c9899d0dda1c2402083c71342274c4d48b47126e27644d649a98cc2064c4d4893513b30e0c33d96be93a71bb40c9870913a61984a9d9333072e26124e9c193135a2d1c99949a1807a010cc3b499d807a010c4aad877123b284402083c7123a27d2487c19300820f1c01e804330ee243c4fa8a11123b26bc330933313bd243e01e804330ee01041e3890f168e24744d5933313b1247602083c7007a010cc3b890f168e1bb438489550e5215b448e89dd266626b24aac6ed298d247602083c7168e1bb401f80430e72643445988ad106e49e446c8b8f134e24b427782130a6203144b3490f8e1200fc02189ef13f224fc4d886ef171e230c460886f106e557439488d912fa15b44e980c527ed14fe03c803f008601f429696770a65064e0c9853f1432064c29f890f15662602487c1930a7e285c48089fb0dde25044cb890785ae0cfcc6749018082010c380896a8e9b17149d3453f8a7e2404c36874c920301e401f804300fa308229fc079007e0104021807d123a240427785930a5a14fc4e789af13be643c42d88b7298a27d41e385a48a7f2474376890109de1b9c68780410a7e26ac4d389a90aea1c34a1f899d078e241c4d68195298a0ce4b53453f923a1bb448084ef008214fc4e289d9121e50fc1e389a08a7f247429f890109ca1b9c277804312aa1bb46878041120e25ae33685f492ab1bb44aa819506f20ce439e88b3115a20dc9b2940b13b2270c2ba870d0e59240629f8079007e010c03e85310b26613c3a6453f923a343c37580c50e022404c27890f120e273c4d789f50a7e277a487c9c513b226ac4f2853f89d614fa483c901309e241c4ee89ad138e2d1c35f4907a98a22dc3bb89072952269a483c66100f201f42c9807b06ba241c49a86bf1261241e020890712da270c109834b0aea4632483c3830cc25adc4b586d113c1240648c890f120e240448986612d6e1b4447d89e18696633a48ecd0f003a01f448e89ef13622844c27841b13a615d438689e1321e215c41f88372bd61014501985f132218641a2872e8fcb1f94c874d3f89ca4ef24b5c96712d634e627596869a3b06cc84d42f1a1e60bc48914d11997625d419d898e9a1f06c43a64cbb868a0d2c4b14c398daa1b7c299474d80f200fc021807d0e9a5534610c6d50dbe1c7c2c985308e9b0ea401f804318421b6c3a686e70a611d36370929d075209ec348807900ee005c03d807d0b2616ac2a380df0e9a0afc94286af30bd308613d8019002e))) (q (ReplayFast.packedGroup 6 0x15f42b7976c870f0b7c533435d880a57aa1acc0db0d260e9ca38432b8dda1bdc6e942f5806e00d47d042af82fe143c031429385360a648db423fa03a405414b902a842313cc0cf4093802e4aac9b9407d85ae0cfc0ca407ba2a20ed4899407988620f8a03bc1d128d1010e01c958e80830314171831c807b05ac0a7403383425c6a00ec3252de1006e1ec87dd116a55c200bcab3002d006632d849a802f005c4ba801712fa1bb400c801d116620dc00d401d802e25f4a57892680375dec4b14019802e25d400b8619003a25bc00c89810126006c03d861b052625ca00bc019012601e403b807b00fa0d7400b895f142e0d2c0198619003a27f41c389408067006450c837f142e0d2c37c803d13f61404019403d803228641bf86f927c622cc41b977b132d00ce00c8a171432282438595d50e550076020804309a5005e0208043003a134c03d807906ba0e2c00b801d055e27fc00d8093047e25644fa9183131d007603d807906ba0e2c00b8619006627d4688801c8067024c4ac850113fe1c644c7401d8126005c4ac83871279005e1bf86f900f601f41a5801d0baa19849f188b5116622e443787e9106e200c01e86190c6a1cacaae85db0bb21cc436586cd0e1a084421882f502de0cac35683bb07820e443eb801730b616bc4d396871385005e049807900ee00cc00b80dd03ee4004a0f804505360b32195d3e31172200c9498f96807b0d2c00e837f27c622cc41b946300f201dc01e81f7277d00f61a5868300f201f415789e9310a164c4e48eb12ec900760208043007a134c01e834b0d06024c03c801b003a01ec03e89e506560d64157823f13e6621420f8593138e15d48d4921a86b3024c4ab807900ee07dc4898399224a1d5c897432b8126255c03b801706b24e0c9e0832a86b3279403c807d0b260d644e3432b81c226b4a498912807b01e403b807b00fa00f4195890113cd00f61a5803d0c320dfc37c809307ee11b44ab8901129900f601e80430cde19b435086a3134648344798fd088db1be41bf834b0c320fdc23684fd138e575446c446d8df20dfc1a58683310a11b227ec9010a02261c38c89b888db18641fb809300f201dc01e8017008603740fb846d0a02244c1cc912722663eac14190010d5a032c416912888db1864020804300f601f431a89010bea1b644dc890b2bb20e642009133224a1d5c38243f7b1b62744aaa438b81260104021895b071627e433685010be2280c30c871913210e2e508834b00f601e41ae809312b624fc1c3c09300820b241098dd923090d662ba921c865726cc4f542af8126006c03d8293847a60120cac6fd2aa501b60d090d4807f03149514019832a01b403c807700f601f400c837907025e8446b4019807e0e6c03680190e120caa0cac03f00da41a400cc019142101b600c893e807f024c4ad8019855e199c27e809300320d6401f85d512021fac4dd894d125e0e24384867d29360e7c4c3403f80320abc049803f128624944ab8213012624944a1803d008223541c78386807f006401f8937124e0e2c9f188ad24f21d1c494403f803213f401f87eb252a22b493c8747131900fe03c807700f601f462682730cfa0abc39a807900ee01ec03e93e30fe622d4437803f016211b494888d6807f4f8c45692790e8e22d43ee82af04e6199c149821312c50066157846b007e01b400c8017003a24041fb403f85be065419c80c5007e01049518379012613fc4ab8a0d324513fe16f81950672031401f804125460de415784ff126e23a444c80b10d82602a27fc39b0cfa0b7c0ca8339018a00fc02092a306f20abc33384fd0dea3c246c7949b05921c4c497893b14ce24c21acc6f50df21faa157c4fd055e0d64495803d008661dc27f853f120223ec330839b012621aa29fc0930736253227fc4ff0c6e19843f586f90e9622fc9bb95ba89ff00f4021987709fe259c999896c89ff1be427f94c90a7d13fe384886c86b30abc4958041008613fcb22803d008661dc5a3892d266624d2157c4fd055e0d6448080c50cd2024c01f804125460b7c1bc8195067220e44a489a305920e6c6c74839812600f40219877107221ae4a5933312a120e633e860d10d90d66062899f06b226d4049894d07060b241cd8d8f06720b7c0ca42af89fa024c41c894d12d219f41c482c9055e261a41cc093120220e44a1896f0cfa0e0c1cd886b27c520e648080930df20e2441c8957295e084c45987e9082e251241cd295115a49e43a3883890db00f402189bb12aa269241cc3890cd2024c41c89a5129219f43064839a52a22b493c803d008661dc48e8b8f13091fae4b4890112dd140633685008a7f024c01e8043314e4c5c4a4867b30ee252a27ec4fd0dee024c4a2839b131e1c24c5388bf26ee628c46d45018082010cc7a44ff8cde24aa27ecab309fa25b41bf833b05ae1fac47144fd872e1c5437b809300f201dc03d807d30fa0b5c4a195af11ad0f860af81ea86b3010402186710be9064e1629314812714fc1ac85010dda024c1f08193130e2acc4838968832713f40c983590a021c24a4f898889fb024c1ac807900ee01ec03e84fd1566313227ec501068a14041f0835903264f8c45988370e6a1c2404985c510721bb439684fd112a0b5427f8195293e25b227fc07900f60d6a27ec079007e010c03d84ff09fa0d6c8334839a52a) (q (ReplayFast.packedGroup 6 0xbfc37445eb8bd6148c1ff4c17982e306c12c824b2355306e60b919b049e473a60bc24d04b6095c8d04c15a35a092c8e84c13849e096c8804c0da21609348984c09ac6213fa601c5551281103629d971d2c8610325fcc25f04792f96a90803097c313a4620493785ce24da5ebca3501622c725e4c7210acd2ed6a9f993c974302c4ac14b73a00643140d9908e96d7068c0d28fa096bb4f348264b4796e206dc0da8fec80130a640044b19a19a3474807475f8ebe073c3b04853a03e12948f6406d80da3f22362c57510a6643a31ec4e90c7a623233fc3eb0061191e33482730e66116433f8b190c8e216445a940b0d8a52ba58cc6cf0d865ada420c67710812bfe4ad849a942f169450b4aef82be078a559c4eb28b6643a48cc5751231143e4d194d885430604082850e81271b940494291852257e41504aabaa4a1d1a526c1172b39269602689a49433080c10f4a178db61b9c2954a138cae19442634a118a26168a003c4a5000e1e6c2044a0d806e2aaa000c0471046033c00087729413014c2208abc9407040422197749403179c96e40cd870a2b2445680cc932f5ea44cb49ff9fc243ac0d0907c93fb0144131808a93f7081411249f9834e41621cfc39f143d0a2e14585d70f2127d601d8039006a3f024f9c715066127be4578a4e93d718ec362859692c31ce442d941c90bf0b841104791949a217c60b87911805217e6048c1510be2e84526838518261bb4c518bc911720e4cc17485f980627bc1d48bc913d62fe42d785ab16322f9422c8c1512c22ed416f885f0dda304a4b0cc1506fe2584b4a828e93d709ec1d49845031227ac60949ef98264dc4aa681890e3e2fe44f5c4eb285a52a24f4c4cf0c3218e23c8cbc90f220e1460a479193d21e441a28c1293d30e5c5e449e78b86215439f48938dd214ac1eb80c282930524062808504ce5d4418c47ed872a0b5c39b84eb0296224c3f6956893cb0b9c0cd837093c31bc460649dfb1b661a24eec33f0e1e1cb24ecc8132af524ee22b893a93a74b744e492b693a309a4137831a939f199cb429426939318b4bd549c7b1ca14ba4e2c4b30b65270e22383cd07f526fe0ef9528937b0c5c170823c928703dcb844791877649ec005474b872e4f54238463d8c7e18f4a464749aee611bc3c8422f8d821b2c4a140cd8e7e1cf431b86c12709002e39c87490e96216cab64009849658f43cb80cd0012002c117458d82fe147c2c649bb8a9626e60e4815c936b0eac3b1487384ca0c5a39cc8c52b0222dc3a4874b10e61b0431b87391a8d26ce95097628c0f181c95b49b18cd61f7441280b1255926be1ca83bc935b1cdcc8549ab87de04ec01849a988c20f524d3c13f0056087a49cc02d005e0f544ac8140912f18ec2cb4541912e4c3ca11432d865a15020d7c1af140123be2749818835f24e433489a7006a00dc39f88b70f7606bc47749a7870a23ba413c009000603b4a8980ce8c07090c1228089005e1072253c717080a19dc22c84eb104e129a00bc0170c05269600b8cf89347005c60d49a1802e3a5a4cfc0171b01212e00b884a933b005cc894997802e641a4c8c0172a790fb600b83ec931f005cc04498d802e41824c5c0172391262600b9296930f005c9ad4985802e4aba4c1c017297d260600b94bc92fb005ca7d4975802e574a4b9c0172aed25be00b941092db005ca094969802e50524b3c017281d259600b93a492c7005c955495f802e4d2a4adc0172655256600b935292af005c9914955802e4b3a4a8c017258500c600b80308117005c045494d98860b245eb494b849a23524a4c16911a92516341984891b71b8cc7080c29137236c44d485f84f656141b7818906f2217a4a1d4410b31250637186df0db262fa49fd0110372427249ec16902990876243973680ab0154042808902820514016821d07f5043e340810e92770e5cc9b406382fe018a402c04b100924de3738aee86231bbc18842dd8dee0b7249ac6f72875243e37a890e920f1a14483493182ea3be2158c17505611c0e32987028267059c09946cd821a1b3225bc0fb096d24be21389bc925b0e0c63240c78492031a495c4f5318924a60749930924f0314a714925818a534a18bc0c5062d0c76062831c8633031418c491d8cde5a7a48cc6f330c5244e062928c91531ccc4544455885a1152455d3a11155243e399951492171cdca99490788be611a480c64f28ed23ee06297a691e71c84b5648e9b1b663c22f6c66f0bd9238e06298c691b71bccb4448d7b03a447246ac03b2e8d2346062967a9133005c226826d2749224618696968267042c099431f818a0c7a203c385080d1bfe37f95ac90db23dc46e950f11e921ae85f81b3207520e639087d0905b192432684c68fe73edc8b4846f22b11fae22383f50c691c66a13943711211c16c8893e704da135c342845f098a428c22087748987130c25e865c8d9b068cb7945f5871e0d9c18dc0c5063517c62a5950883ef576c0fb45db8bb6636c13b856f16f5176e5b78b6b0aea2dca2ecd2bf09863c7229fc62f27a1037ea0480e301be138c050868723a9143e00b976a880f0dfc1c18a3c801b1e6440d80cf001a101a280c10b2e3913fe1e2842707cd13f60be9480846700d4078877e83fb07f4b86861b0465134e01a80e90ee512de25b80de88db147c0bf989487ef501c52b438b8096) (ReplayFast.packedGroup 6 0x3e6638987151a353e4e84c91610a7645c27c7c4e109be022a7c6c08731e50ede132953487670edc1d983b1221d0ede89283b722253e2e3b4917c9f131da491e4f85946228d430d8a329e7703ecc804ef38d363cea4f6c0c313da23547794f83ac360c6a792c68509ae3c949f34f7facd202fcb26809d09913dee2d28f732cd24fc27bbc3450e953dd694d8b8e9ee7168c2d2851730ed3dc673294390d753dbe8778fe5034242027b6c47b0d753dae83a90e303423f6a7a8cd7b016230427a3d0591f7206848664f3f91ae44b2452c6712f79127e337865b0502229424f84e12575217e093830510be0dda79ec49d0d36197206fc0fb01bd3cee353865c9c4b06dc0dc908489fb38b427e8e249e6b113422486b88c5f1a04317860e846f1a1c11d823728b93cbe22491da9e57113422486bc9e4f030c21984271ef9324e1a2834b19253c4e3378f129e4b406426342d1859e0b440454f1f8cce13444f34ebb9d76444a4f5c73f13d61cf278ec6852ffa13120f5c1eb06c6079278bc4790d753c5633798aa9e27128435d4f11a65e4cc439e4f0f86761d2a786c8bf00153c26330879099e70c9c6794f019e0212720abc1572bee24a2781c5a522f93946348827b1ca20b0a780c46130193bfe9fe82970536405a77ec7ad1119001e21480069df741dc7ee81a121c901b603690629df30f14213840a9def40448b790cf22b61e6c8b24ef5911a053c08890429dd3145cc4a4edb911a00343d74d8b84ee062c5b7499f8396267a170d50305c113f63308d8a8233046427e44d3808a134a124c2492bf5169e1cd85a69d8f059cb304eb181fa3ac269fc1671a7d24ae23097d286531a1419442af8dbe0aba232c4651255263e015898e83fb093c0fe453d872614f2761d1652e52456a71ec3d51c7926ce806905721323edc4d9888c80f701ec89046038c12180a75ec5490aa207aa1eec3dd1f6d3aee7d7828721ed0026890901101d600224a4d133224242748b2915b04ae25226dbc0f11b6d3ae69269221076a47d275ad2611fc211bc92a4ddf9bbe43c4129910e9c7f38fc8974e63a0ae398c89f42e1a3c2091417083169c7b0c1471e4eb39fd23e740d08ffa9d633ae4b2c4eaf893e196c105895a9d2b07046c44e859d0a3a52755c0ed01e6407a74aceab1d29366e6cd81850631366e18c946b0639354e6a98d9a9d5b43b483f81a11fc53aae85c91bd064e4852751ca190cb93a86bcc84f8801344848088e9f213a00248864e9fa2664274193910c96e33e5c5b84e9d840e08f274bc1a103463f6274ad1ef237a485485c903301d605a40044e93865e0c9c9044e8fa16e428419190a89d0f09348d9475d8eba1972742d03321ce06cc85c486b90d643b2741d0ed034a3f8a732c2ad257d36266c491209c9b04fc08c8e4c8527433c84e81b522a108fe149823f1cca479a6cacd95143a19a451b4d95946a28bc5158b33146d0d961b2828104fe3652740d0990372403273fc49b0b4939ee8888fa9034e412273cd1e10635397e0b48e5e8033193c00c4e7788c602a273ad2b7250a0c6a739c28101c139c63258657092d39b61da91109cd7192c32b849e862b0c5418c4e69880e294c1bd8a848cff256c33f82ec97cb5a0c4f28be490bf0a04018431590be0c52733c3b523b9399614e919e9c970fa472549578dca1b8c4ab4e638346432a730c9890631397e19380089cbb0b8418d4b6b8096011c84947a18f4239ea5aecb5d16d63e9c8214e5ba27e3edc0d290ca9caf42648a681b521950a4e149823e9cab0614b6385929ca702641084e5184be4a12726d2cd18bd392e1d5819e9c93415cbf88fb69c8f0eac0f54731a286416c0d38fba8e5f10fc210460b8676340a1e7d80530be0f3c30546c18e5e1b043984e4381460392720d75d03d5007600e879c9c7f447c1da914e9c7b0b9c0184e33a14e47ec19791a485db00c44ac83d485d70bb4822904b05d64132717c1792eb9383e0b696ec9bb300dc01d80351f49087e10f96171bb1304e609904102d2412a60bc2470486305a6d3cda701e603bc7d94e01806e00e401a8fa29bcf3b9c6f387909bff326c13b4df9887e50aa46dc6d711b537b6192832f220103d6b7585b101e9229632788a492af049c4ab4dc7808e371a6f1c4c90996119420f4b718d2251725a3cb71168e3fe40dc90829b0f0c8c84447119b0e1c426efc25104ae43ca6c3c0f31b0d37662e986e8850b175c1428790879f0f3c20d49ed8072175c21989ec9b8f01240228fee9b73011c6dc42f180a2097c04542ed85e20bb417790f4927f24fc8a842798c9e09e4a9a4db9808a3fb2609c16d02ce4232606cc13181936de3d1878f2ee136d6028808a9b5f0a2c87f401d8f5200726d4c26504d60c526d3cfa901e244626cdcfff01d23ea26cccd9901e203b47cd4d999f6603a48044d9592b214cc093867e9b27433c80881b3213936461d681ea8e2356fc388901a9b1f0994135831a9b174f8c37a95c09b1345141db91329b0f03ac8044d81890e5cfa6b0c0530876022a6a9c0eb01de3e6a69fc10b02a134760bb975c81670a240594d1182de059c84b4d0faa6a0c6a67cc66f323932ee44695a30bc5179621f85e498cb05e42c94c4d807651ea3a4c42f078a1d22621c64b0cae126a3cdc4a500261e6c4974c41a9561da2610d13d1f6a06948644c1b818a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216cb47430b868a0df4379866280370d7c6bd8dfd1c5a30441c68e1309d60c2c16f83ff2f72006c64043ff9c5a30441c68d7b03125f8c42d88b72ae10c2e2d28e2d18220e346bd838f1ea230447168cd7071e0c2cc1c88b519021f741ec435f87fe22147cc82df16c619044d1827b32aa5ee48eb845103121f641af8dfb194a38421afc66906be40f46d1867b0c1a09da3eccd5117ed19063208b510fb24c4463f47d98cd2539c6f488ac899b37ec70884cd1b6119066078c01173e19f49c243ff910a3e6416f85a516c60ffcbdc81892f5e19046fd8bf71bde4db4adb4641874e35446ba86410cf622241ef903d0fb235e44d08db0911335bc05888891fb53546607903d18010ffe7a18b511bd20ffc45686370cfa539c63f4b519bf62fdc5a88c68994b13ac2ce885b118a508c2388cfe912713acc87941d1aa122161c78ca5110a201e4d183f9074e6554b41880712b5221644988851bf6335463f87131ca26282442d7d5110932961c797d50b4a3294c1c923b19ba3e2a652c8932faa32946fd8c7f0cfa35d2652d7d51949394619d8d34910b39446f78c6926022212728c7131bd222b439f951f0c6e3f52652cca5115a49e49b28de91bde359c634994d077d3296ab8951f194928ee1fa8a3a9bd31c4c93c87450cfa31d42758ac89127303c6008bf711262eca6bac7130e8a0ffc45f8e1126ee56da51dc7012f79143e22f850e9343064cbfb48938df252b2444c3971a490ffe9c283fe8fb70f643ed829e901f31746ac83d917d917ee33793f131fe0ca22f2c6dd11250f3ea4a853086bf365c7888dee85cb4f8c39d86690f2106b60d6856d04ee2bc43768a932a92227415dd377125a292a120d68115d506b61af82c12c7e58d40d683ab0d060904c22864f04f60a0482180e11e6a31940f142418b1616c4b9281e70daa1b7c0bc85e52d72164c19485a5138d027606092bb1fd2597c23f866f013a125a0d6c35f0b160b045c4963f04ee58d42b68189075626840ce962b0d060aec0eb85b128422d8c1e782e504f64c4c1618e5104824adc1b7838f0bea11a40948ed72c1e57c424c85fb03590b961af82bb0b6258d41d58b8903ae066c1e7872f04ee58fcb15819d0b160b042b682d3101e090c443867f2d0609fc172820b071e086c2fd48878b4a3cfa1e7c6832c7e58ac1608f97291e164c0bf888704f64c4c35786a9079d221e38e94210d0638bc443802f2d065d7c2fa91e10c2d221e38e8f97047a520c3819805110e525435086ad0935221e2d2914d220e403484c829d065e30da15dc35f075658fcb158e2f058258d415d8f7b304e1d961698f3e857758d4b1f8b890582162c1af8e2f075615a45b194210d061d9413b87d7033a066c4d0856d313a4d9c13d838f057611a42fd8dfb1a3637dc6fa958d068a37a22fdc5fb1b62389c1888e2288d300bc336821b0cba0f1c23445fb8dda628c45a88b310ee20dcaa48d2f19fe17ec69842bb8e5e1b5433f82410b4a640415d86af0d5219741e597ab2a6a221a0d6c1ad1bf5221e75a93fb1ae906b6376958d116622dc41b87bb2a9206b45e380b119e1203e4078def1bf631a45fb8df70dda22241398669110d0d7e1af8af304ee15b457886ed14762a4a1afc35f2c6a41821afcf732c6a0d7c2c5905b05822e24b1f97e1133a0b4a1afcf730b1658d482d87691dca3cac1b0835f22fa146428585a5092a1ba47b686810e4541960f184b903cd41863b48b632289416e3b493d30a3645f2821c27b05a53dceb1a87691ee60b04a104f73a0863dcc8be4f2b9e56519403d504588f23bca821c5b322fd40fe2d989f89e8737bc3898f429fab4e146654f519ea25ebc7ea4f439ade300463a83bf1e860f6281ec713270a0f7c31b88ad29cd40ce8bc851b1e8d40c68258fab0342430a4fcd14113f23ee2815c51b2479390672081e8a04f1b9c6af5025a04e480485791df2362397e0758e5ea03b193432986b4a03710145594fd3a1ba41b40d08fd29117016c4455017876a480a7e5cfcb20ca068486b4fc19f82453a80acd1120a93fee126825723453fd607490109b971b5c3718dcb0185310e06183d7188538961a5833b1691357e4c1837691271b5c37286e3112535566668575198115ee6af8d550af635a20dac1b5205642cc0d990e2836b38947fd81b51fe932de65b857b0ade331265bccb70aea32f2809d7ff223920f6869883c8c6718cc318808aa017080caf15009888652d27cfc4432fb50dae04880951f3d049eb2e836b0502049c0184ff3808e01147f950018c9a194c35c4fffacba0dcc140867e9ff3111c4fe4e6d8c9e195435c4d5f8aea15bc6af43b3876644d473691229fdf0c9449e4feb822e00c2740ce8122990ffeca18d7887fb0ffc1fe80892e293f762bd856f15b1208e7f58aca88f7041c23d400382d63f72000c82300021dcc3cb80032b793fae2ba8ac29fd3040423d4fe594a215d45234fdd82e242327e6c03b007243e27d3cfa72236402c89590971cbe441223dd64d297611ea7e1d267217e14ec92e4fc1a19a06d484d4fbb89b613749724fb58dbe14aa7d9d21f24d61c9c9324faf8e261c545474fa984760b0a7d3d11b01d6402a7d2c169212d3186630857b0ade31ba630cc610aea316234ec69d28493e8e221843d07a93c263348f089f43098474e4f9d8dda55927cdc64f0579) (ReplayFast.packedGroup 6 0x15dc1c7837d0ed2451491f81cf19ba48a486997ce8aef21e42d385770e960e140668ca32ae222b493c847119311d2e6548ccf284e216c4628471193d169e43c8cc719820e1498088a88aef006c43c8577019a19bc444850f1762169c61245778e26006c43c8ccf09d62b2443085c10b8610d42bb93a9199e64fc38984eb15921fec2358c9f12f625fc1cb874b06820ef44d0c0f3273522a62388c9690f30df41c788a9071e0df478788792a3e1be4456936524f2268468c8bc3264a169c0c4983918652686a569379100e0d6243cc37d1e1e348400d837d1e1e1c4c43c8d46921f33b467d8f1f1a4122a62d28f88914716cc91d489780de3cb244ac1a120f51f9626887e491271c3443c48899aaa33347ba8cac910b0e4c1dd4879b2825394a5446ff8dfe15bc4ec485991b22ccc44e863b31f120a622c8bb4901f062429046778e5e19da379c6f313b91f7e214939a8fb7361470f89cf1c751ede37696ae89fb5ebcad584fc818302fc3db80c08ef3009c01288850285114e335827308a51d3655d836322991b2e1a286ca8e531a14b3493f11efd1bee2e3867913591b3e1a292028bdf17bc64c834519990f7e38983de8d970e4c1dc435987360e5c61a42cf874e4c541ac838f059e4a14a2b46c98dda1be46624677a66e108a1abc27308b21cdc33b86cb0d9e0d5cc6b467788b21cdca05989f10b21b249074663870a563214fc3930cf20a7a2ffc393254917be1a58f36895712aca0e4597ab6e56346024539ab6e5634ab88bdc899b563426644fd817e0304b34802500fe2bba266cce50df238ea255c7df07b1114eb4683d887bf1c2438a8d1e86bf3f8c91e81a720fd0cd636f8530865b1bb439440cd8e2613ac06641ad870a3c420c5cd29321e340a00dc0ab0036062c1d5801504ee616c54981ad15e21bb41af8a6504830d143698a4a831702ac55c8ad300362b7c22c832d15da101400a827709d61cdc57886ed16c654b45538a93068a062caec866104810cb61d582770e1a005456f84eb0e6e239c2e7871d15e22d8c376943f154e640c57585c527c622cc456889526ca0b542ce81891abe249462f418b880a1c5c39d88b5116621dc41f9807065a114a095c3930cf21f6a06cc09330c102ae00d81ad025602ac71383ab04ee062c6ed83350b6203641afd6b50dbe1b542d883ab2eb24dac06d93150b4a1acc295927f0995036669a834501b10cd669a801b075638446fd87170d0636c422c84050cee0cd463f827b06be216441488770956281c2ff435f9b623844c878dfa866b19dc1c9822d08a621e43bc829f181d036669a8e2718fe0e4c11688a3240d02ae5b1835f04ee1bb40c586d502561cf445a88b3106e02ac6fb83df1b8502ae0d6835f003609dc37683350b620eacbac873d115a4d9445a87dd116604ac34180d901564dc406d931503121acc52d8451099102ae41b82770dda062c05595490bf61b7c36a85a5101e58dc29596b924fe53a2055c2770dda30dc5e38dbd07b202ac6788329b0ee49fc19440d9906e006c2d8827703161b5434181ad13b6373c7068d25068a5deca3186191c165eac276866d2fa2510c93f8ccb0b4a036410d89ab2c6d0cd61af82770dda062c36a812b0e7a13f445a88b3106e0cd46fb83df9a360d14bbd94630c3237d433697ab0bde510c1eb820d1ace26c45fb435f96c6006c13b86ed03165ad409584fd066a37bc6fb8d1b1b2e628c1a288b3115a20dc9b29463281637d4272866d0e021becbe88cc2866b062c27e86ed066a628c45988ad106e4d94c878889112636b41a2977b28c6198a19ac18b09fa1bb47068d251b4610141a295d9066a186430d85a51c16628c33687012f5622cc2f794952fa248bc908830119950cfe38097aa866b38346d184052bb2186c30c83de8257006c34185cf0e3a1a2413b818b0256376c19a8d35068a0eacb5a935105be24946af8983181e2d8c0c4819d03ae13344ac885d100653cc7d48c7e866b006c13b812b1bf61c3438e8cd52faa34d4b5a8e111b621cdc275833510ae502a19ac2d70316376c3a68e23061719b4ca4412b803609dc0c5871d0d12173c34186ed07565ad409582df124a13945b184fd1abe13cc278898303120674018846905ca22cc456883726ca16643768d2518025dec1a286690da618641af823b300904ae00d871d2d6a09dc0c581b12faa13f4bea86ed0e7a1bb40c588b3115a1fa43f7883726ca0c2c4448c9b0e1e5decaa4861908726014114833f19860b5c09593b706690cfe27588970b2d0c2e41b87ef0fd237bc6658d250e1a0b5cc2e928106160cfc30c820d30be6014a4a82292c460cd47058539121d222668d990f19fd13f6b8884fc87ff13ac1ff940a910b19c451d4663ad0236aa2cbc4eb0b2e643c3218caf0c8233fa27ecdc31b9e34e46c643dfa886382a1afcc6918ea34e4628401b80362b7c1af82df15e62b4c3898a4b09fa22b493c83df077e0624bdc8a6489fb2bc4496827686bf006c5788a7d0df2006c5798ad3295a2b7a00dc01b06be37f47168c110cd20e3433182df1c262214bdc8c8104ee33843b486ed1a7236f46d980ab322261dc30c83d707ea13f2442c35f1bfa384c2758e2d182206242cc885b04ee1f6645b892c8cc70d7c7168c110cd2335ca3e8d371bfa384c2758e2d19ae1be438d82d71215190638d88a887ff)) (q (ReplayFast.packedGroup 6 0x17f607685fc8fcb10e4218922a8fb7000c7d347858cde400424d474ba27a1c9c89146ff8ac6014c4ba42238daa1b642b2412d844604b465e464381e2594a305c60b008e4262305d05722e2426401b96670f523bd22a6c3250bf915162a68544835306a4649860a8c8340348839099225a397c88e45ff9a2240540b590408aef15dc8b3843122a915de21a842f22ad157e02380451fe1143e20393aa8a1341340b7913c88fb361c846420593f6081445243ff9a1a0e5c6ee43ad84c24bda153c89f1885064e6228000832340b42af8564828757b479f401d828a050cada966c80030e3c0c8801d0326550c4da8001199e331c00d81930b6232ccc87936510c252a46714191803a064c1d588670756070c62f86e1234d0076153801d070a0de40c8800103260eac9b38c9f26c630a2153c313003a0e141bc81910002064c1d5968326ce1f5c64f823d18524d5466f412d868a325200ec38f003a06442d2923a803b0e3c00e819122810076096992d1e4207040c880ab000206c44a9963508fa42bc9139071240213ec00e8ec6825b064409691408397325c1a28cc4825b02acb1a81930d06064400081b108fa04b41d687530396071c91d82a71ebe1422153d63506260d546e582a70692597c74e9024854f437c83881a11fad04b600080ab2c6a11f40c9868303221d9c1ff812d0daa1b7c531412d832602ac34181910ece1b7436f86d507fe1f5c000963506aa19bc194812d020607e40ba81ed0a1e506c2d18417054d06a66498cb08323064c2d880ab000206440d48385198e333c65487e5196506a6055819303221d5c2d2838f000244fc4a981c92c6a143a0c8c00103220e041c28bb883230e3c235819300021d5c3aa81b106aa06a489f83b3226a3b4c89186b30d5e0d24be085ef2276450c7d6843704b600d407881910312075c0e9822f1b72400c8478169064a4e6c64b8c9d094a1c9c559419184b643145ae8191205a157c847913d064a1c9c20941a986aa02ac337819300021d5c3aa875103860724b1a850f0b4606a46e586571c625b74292849a8a1f47fc91290ad246a0c9464b8575193906a62d181a90a13149c28741a9862606a4081904306e513362289779082d06a609680fd035111f665b85a324690d2607f81a9a976597a096cfcb099a0ed47e940bd86aa448a000c34903520004096837d03260d548a083630fae17ec05e912e86930e3c1a444178a5e11f42984349835200040df812d27e2254c1be80bd240106a60c98001069206a21e7ce3102f64bcc35d434980020df41a4838f22810d260c983ab071e00041ff831306aa04b40c983cf0fae58d46e585690e9e0d221ffd02d02f6083c0f643498cde0df42bb8fcb065202f21a3d171201a001614d8c6080030d54000800501560df420b82eb871e448a000c005032616c41aa8001017a44ca000c193025a00141d582eb036216c40eb81d306aa0df41c78000817b0cec1a581310bde5f041ff8d02800336e427d846b226a448c1d99003211e0d2419d83470d6644ec35780ed228610dc00084a52272525489b803b28f602f400887af1fdd0bae002837d05d60e3c8a242eb86aa00140c985b1025a06c43aa82eb205a61c41c7837d1da644d489183b3218a423c1a483470d665b34023811122761abc7f7913f22861ea4b2f84372ca23eb2175c38f06fa3b4c1d982eb16ba398c1328a192cbd00160e181cf000a14222d3d06b21b606847e84509871e35741898953079d105e19d834b02621bfc68943cf86fa168c8ff906f06e2526468b40058326073c0e189532c6a04b41be83cf0daa1b7c3a8838f082e05ec0fc813f0206001480b9228882f298c20b90e0879f0e3c0c985b10392254cb1a837d0a120f3a294d22924060ed48f145098ba2173c7998ea71eae108c2848130879f04b41e78e3102f6143c0fc85270a5203f424c43cf832604b42d881c3039e225cb1a89e506e23ffc4c086db079d15deba097848a1f05eca2a44cda0be3f140d090d0844f089c13486711d4511fe23f852c882f3a5c83942cf99ea1344681422386760d2c68941a98756219a0c5cf8d2b8904b62d2812d06fa0d54be081a8825b006c2d2812d06fa062c1aa890f067606a61c791fe8317006c2d2951f115a4d9445988370df204b41be928306aa062c16b833b0e361e142758d711e3e3692096c1930b6204b4be083550b4a487a096c5a5025904c619d834b1a3d04b600d951f1172200c45b87bb115a4d9445988370fd21be40c9837d07565ad4c2d86d50dc21b7c38382cf18be06240d481ab006e04a4098812d0446133419d85ff082e0f044a78c6f04a203bc14392810b020b32266cd091a3e14bc2b6928084474a0c8178d290bfe31da0c9c5770326339c1c28cc9044632d4668990f10b622dc266873c844715dc0c98cc919ce0e14287845f19ce088ccaa8bbb18564c741c98ca08a1f339c65589cf19a1064e2bb85a700360df46f98e092a3e22e440181931ada22b49b289d70a1e36842908189133a1902287c5770b4e006c1be8e092a3e22e440181931ada19bc28786408327382478f8da11a460cec2ff83c1032631ca320cc730bfe348a2d3c01b0aee0df42d3951f116e1ddca5487db003615dc2d3951f116e1ddca5488b9100622b49b2838f100e1d2c27588830c76190c3208d488e97610c9528d2c8b4f) (q (ReplayFast.packedGroup 6 0xe4c0a64cbd86d2620a392c7250b6530dead18ec68d4b1a940e981d722fa030406285a50b460b7c1b48cbd28425f34248965f01ce30a42d982c1186d32f61b480c105be45f42d185a50d4a074c0eb81b1018a475c2d992c725d64fdc2418d9914f91a968be8369195900266c980088d331a643524cb7a5d6164a30ace8f064a185265ac325217d32a63418ca899674e6c9c8992927d932be1fa951a995b16948eb85b8995319bc78b865c91b7193c0f196cd0b4a168c83288da993b587421084411cd9326e28a97508407031418d86e9040625642d14c93a97601fc03780830caa193cba0865b018203142c9974d1bf238f49754c43968a2d0c8bb48958c9e310a2d4c51b30b1157e292854b890616a2249c54b0abd00166498eb31ed6124c00288949927256429748959fbe22548744c7386063cfa61fc1852c7e0d6a61bc1b1097e29f24e2d2c7138930a697593f690f3295c3aac4790b4914265998be4892b0d1461f40c18a1203042e7864b0b9a1b9432c8651071e0dd4af694212f9a020c04086350d7103062848c29071e30dc24a80c1193a1d543a8965f028a01fca5d44958a12143c1c78495186e0d5400081f32cd221e48018ca5218a06dc8a28757226930de00081f3071e125428496690ed231cc8168d9300020d546544c159ff63052614c4950a1200041c781f31cc6326c6498c372ba21d543a8866f18be5d0436d8c29257530de1c784950a120004b34835503e630dc7314cab8cde3fa435d4c938a12000424a838f03e603047314c37a05a364c652922092ef1a0c3378fe90be61aea3fdc54731d11f6e809913e8ebb0db43ae4495800214243ed85a5090212540f98bbb2cbe62241a494bb06da31d23edc38f0a1225dcae895ed0a1e00040f9835511ae47fa294c6bb0cde5eba284c5090ff61b9432c83772ba214a2004c7db001120f63848cea8a4f149c403c3251b0d149e6499090828b05142939454898719742618e428ff7142400081f306aa1fec652838f100d1fee2848c370a521d5c62f86db0ea200040f987fb205a51545a3807f071e20f23fdc509000207cc3fd4ca9a26632967128b35068a2cea294c00103e614241c7852896872d242ba8b42986f1424000838f03e630463b48528969b30ec6198575186d1f960b48171212d1d2e6f6908c8e631cc43878715172d1cc65a487091699190660887228abf3cd46324523897250e2284c00103e6142476f93e901860f5c36e86e50dae1694c3b85b5071e25cc28795d11ec9146646a8ed88a130e3c320800103e616942d184fb194257443b487510eaa19bc9d0819f05ce047408b83e906de1464291850f003214246ec9877227a1accb0686ad0b6a1f9473d8d530abe1cc429b82592afa0d543a54ca1871e327600081f30a1e4512320c00103e60e3c72492cd00fe021408b80a725963e2c3418c9d1942328cacd86409947410c354865c8c835a0c00081f31c9240b4989823d0c81328634195fd2619327600081f3071e3e2c72492cd25960ea4ae897f51b11190674086409937000464cc1f31f15325e46a89ed1ef91226244847931111a862578ef28d2b1a543509888992b4494649c327220531fe0f9914498eb576c1d94c738ed2068a629d1bb1d2642da53ed47314f925de000984a834745140d1905c8917122c4bb4c518d7a591c35d4c43840e14fa615d4851d85000e0018fa5225530a603f9454984b1ab42598612982339b430298e8981f040c43f4be58b6a46742dc4bd7b0ee117c93f8f249667168c59985a48a5314a48a24bbb8d061a142dc4bb997ae2d5a435c86b12e90cd636a8334976b25644eb48db8a4a61d220ed2d3083911fe46d847e973f168c6e5965e96c71c9cabe4b519e2a1facc3b4b33b0ee1494c004aef97ca06740184aeb85360a5c7fe4a7da5d24174808909d290a3b6c8b2400186aa0002532ca6327a521e643c91229477094c12d9198940f00dc01d90788dff25fc1bb4615865e46b22d3c06d0b4e0ed477d45fda19e42748b78577022217f2294d8a5219d064e1d3819184f64cfa0acc6bd0d761104340841c800300040c9852903220564979861483533a2c1b74191871e281c44b852914da0c4c08181a90002410c37f8190940f064c30ad17f035306a40e78cdd0a520c4c08190430c2906a60c991330002064c9e085ad0a1e06a24fdc4872eed1bfe0e0819d2d060dbc37086fe8a530e3c0c989fb0a52143c91f45298326073c287852893f7064c6c449dda766276a4a7c94f1c6642ac19391ae8347068c86749dba28a3ef40d3905c93b33fd47de45fda13a40447e68e9f0bf9275e1fa87010a61270683f90ed034648f22a6c1690a991e6e3cd91ee936b3bfc8f491a3053a407a4d5d0492096411c7f38e5f20811e6e8f6901f23d61e6c86a49a39dfe01b229fc53f047925fe32793c692f71a1462986ba8a7f14fc1224975a17e471491091f51cbe40ea4a9c42b08624942373c25b1d0d064682196790dcd007600e8190929f38cc1928323213d243e3048de0915301c44b7453389de14ca111c22329e1229666989c10f211b9e2b282230dce25f244fd1ff21b206947e746338c66510a444d64b093a258c1bb469b8d363fa2403c80722450076277801c900f201c7d541a98bde5f240d48f112f8121e6bf5904a900f069486147fb871e2d720c9c1930ed1) (ReplayFast.packedGroup 6 0x73c092c31329d6169a090c9a318c103468f08e5d0479029e24185a480f71a0c6284043818a611416f896c801301ec02680430012030405387510eae034416f89251abe168a068c009014e1d5c03d96690086030455d830301a216c4c2296cd1e7d03460608009014e010c03d966915760bf41818757308a561432785d91e7d029e3b4800880f7010c00480c1018a01ec05382df0a124bac96395d10ed20c14c228751050225b42d1856700ea01cc03780711c422aea053c07b0012030406284ef05be310203dc0430012030416f95d10ed21a0cc2287512b0a196c49280d10b46162c49298450502193c16f87692b0a0c1434180c500f61a6c34e82cb29761ae424f808300de01fc4e18c9b07da60942f39169223a0484a0b81b5014d01ee0628abb060601ecba840d19abe01cc027805100de630c2da8ca3168e23fc5ea85a5047d029e053825121f9029e2ff8f930c1501eebfa8f3e8087002402180a7009a075c04f807b1f7e25ba053c0d10086002406083630ed201ec2d185090d0616bc09280a71d0262246c586a9201a453488e931305362c9c5958b3126122cba068c043001213bc03d40438012010c0eb80d12afe01ea068c09f03ae084403dc0c1018a1da43a895468087002406080c506c61da41b486830ea224941f4807b0156010c2d1858b07a619748a686a903260d1c88e404380121da403d85b101821d4449282df06c60314278804306060c34508851512d6050c3b4868306c6034424c86b30d5a2292068c36925b619743548f3e808700243b4868306d2010cbd794212cbe0b0423f4043818200243b48751124a13c403d85b1033a02ac0e981b10d060da416f836306f2031417480d10bfe078419c830105ea1694244851108d619bc1e39889008615dcaee92d70526150c0a997450f0a0b141e087ff0ffa20dc9969377099a165c70b8e1928c638720a9cdb91b32380427d86830d12183c4ac86af3006054c7f69093210e422c128855482a736640a98367072614047d89051200e24a4b0f8ec68a0314ec28093ed189d010e6cc83390bfe13ec7f990fb0aee425c2e0905510ca218c7638837265a4ddc3d184cd0b2e010c3608e1c82a70d9cb7886a502a50d9e3d587af0f3e20c476393ed09a90bd6806852d292a458417a866f1e7a11dc8b484a5213245c429d89b285eb4b6cac9949522c24b6c7fb909922e219748b4853b0d5212946698be283c317fc06087690ea2249427884fb0d060da416f8363018a0ba418d81e10b4a1224288846b0cde36646ec89d331120b0c381927505260d9c17a8b4d15d616a47f6829d211116a62a191531b8e16a43578c0d19664e6c08593ec8b5326ac88b855d2229150e8299155212a15748ae42f585ea44aa1b3c8070e950bd68af915712964412149d14b228e4524827855d212107862ff84fb201a14b48968045292a458479f86af0d661aa417a917b22da36648b4988904b6129441392db08d632ca068c0c100121da43a8892506d20b7c1b1963f0582142c2a1962b0d06031418d89d305861d9203dc0c100121da43a88925018a0fa41b483630b6a5f0cabf80a727d2067c25186a123ae63a44c88e530d2a02342d2866d0d52119c6398d99201a1d348bd911d0a5a45a46ec80450536034421b82591bf21e5c0b2878080130a4c0048367018259a49e9830303ba07848be984511b601ea27ed84505be5ee47394009818200242848b7f00120a4c0ef804f06ce0304062984509fa260cb5c917d27a6299428b8c9289fb0a4c0ef836709fa5ae49e9400996fe002414987df0a6e3c0c235836703c6030406284fb09de24941b083a7070e15242ac8a6306060c348be8ea90922120489987e50b521a649598a3b0bf916a63888948801345f42d180c1018a0d9c9e982fd22fa16a418191330fca45dc3ef92c7061a0a4c29b80591e0611ac0f184fb14ce14944fa895306c20e9c4ec87593172002443c87928fbf0d9c14981e307561f7c3928f028fbf0d9c14981e307560d9c9e9917d166616ca2b3c56711525d423acd18114762d8a352c53b20a11576b3196312c81155625287de8527155406080c505be157414994ab142245f2149c55d2a521554060836722fa1a9450882930eb62492352c55d2a520304181855506ce0b7cac280c522fa44cc50885a9124a4b043ad9845188663ec293455d8aaa0d9c781897727a512f625e86850972406435d455586ce45f406080c505be16dc9638f030a12155429b85a308d613ec2dc852509463b0a2aad2c70a6e4f4cb348ea90922364c77b45098aba155449243678a121a94060836706060bf40ec81d7018a4b1c29b917d0b4a168c29284fb08d630ac1b484790eb11a963528b7e8eb3295c03d46a58a121a940ec81d701820d9c09e971f061a0bf418180c506d245f450885a90a4a169437483c70eb2597c4fa91330fca12246cc846b06d23e5c654866f0c72622413692750c6a10943c9c05921fe45bca42825327351a961b485b322fa475c2d2450986ce045cace836706c614248be4367818203148be86a5197a1e4cbd7942109220d9c03f971f0b46508416080832f9a59a4af687110a620d8c36f8f97127e505c53e4cbd8e3e249427785a28f2745f42d184fb22fa030417483630b4a32f40d881d703a6454484e905d1f7a40440b3810b026e1e743c987a91252)))) (q (q (ReplayFast.packedGroup 6 0x192c0c289712ba21da479a86b90b265dbc2458de686430ab422687752a2213ec2e685cf2e8a03fc090800f048e1fc406185a508d6146217ad6e906261dd2156cdcb0b450a9eb6783168527194435c428b9daa3b3c1d88ed2842b17342e7805111e22974476421181860f5c2e6804b1aae23aa0c9c0c30b9a064a101cecd01de39120f7c5b5075616ca0efc55b02c1076606183d70c96174c1339534815302a46e682511dd504960928edc83af0e5c54641b5800207ca0c9cec91da639141458ee282a706a49f44143933e1d9a092c1711d9d02a66e68f1881373b4c72281a51d6d026600081ee80130014060800901521a0c04c82df06ea0dc4c8a809b0eae509465540998182031400280992f9a04943a8875707d2249413e96832d425084327865b00de00c44c183cd3271049634195ed0a5102a60048005018202a416f83750caa026c7f494250ed225fa054c009000a030404c82df015207640cd81a92d42193c32a94bb2f9a57b435c806f00fe0494b0295cf124d0496002968301820b7c06289590cfe249496386050e4502a60048a4d2cd2030416f80c501523e2c9d985b70b721684963848131d102a600280c1007e57b4493966905be02640628211024a4ecc2db85b9177630a41c392c7105a02a2092c52f138e061465b4009800a002472d8b5d01820b7c1b881250eb6284449241258012001460840a9ac361ae2004c0050182002405496830b4a168c3378125028604f429282df04fa5b3c00c83170d620eda0a1d6831b5209f401f90432bc6196c6574125824a1a0c0548009000a169433793a10b465a0c0608143022e2844599813d0a4a005c49285af04fa1c743a8865b193a0bb4039835b1b11050e34180050b4a19bc9d085a32d060304062892704fa00fc32d98cb04ce08842f683f516a216d464e819b05da01c41ad4125800a002405496830182049408b801702865eb40ce97f52c0a149428989252d9e09f432d82df018a0c5caf182651392410c391806f258e0bb20a1c0c1000a00240548125022e005cb4180c505be09f40ce865b028605f4bf7835b0a4a01cc13782ed138a39b20a1c00500120eca092c009000a03040928da9124e09f4ae79042824b0304062800513b60024054812503ae5a0c16f892704fa066c0c9803f033a196c7d0826704420d6c038803102864b1c4b783d512560c820a1c65b000a030481f8143124a1c8c61286408287260c1e698770b41049600280c1018a005c2db85b905c6249c13e97ad258e573c48084d70b4902a60048005018203147248f8b022e1a0c054968322fa1d4435786a92742645c16f89252fea5d44b678c9b12b20c5c96c8e388153001400487da802f57f413e40098012045c00b81d9177622ac33785a4802f3e2c3ab917c8013076400280c1018a39245dd978f124e0db401f80092bc619b445583e90eb632b2004c26703b20db406080c5044219b4455865d07d21d6cae795dd075e501444782bd0c0e64d2002c00919b20024054817b2db600140049787018202a406183d70cae192c66e81f3112e38c40e6849b12ce04ec2d08016815300142e680090dca174c06080a931620492054c6dd0dc61b940628cdd0151049618d8313044102a60f98897039a25a200bce591d8a3da40d08e91060605ec7a083b525e63ca2004c009000a196437280c1024a35cc00b95ed284a611401281df28ce26fc18d4017800a04946b9800901860f5c32b86590c96030476f8143002e39fc359815301526114156961882a7074c2d2836330ee2f920a1cedf009e1b940c58d8f063616940bb8f8e824b002400286510cb2192c76f8125042a611475495d10d75049600480050cb204949ec89bf30890496002800901fe3b7c0e985a32a52372a07fc6510c96124a004c0c102860c0c09280050cb200241358edf02a6062caf680ff05a60ea4c224153800a3b7c36e86b3234e0d8c75493d88013050c00286510b9a192c2e780092b8e1ae2004c00502860024ae880c10602030c1eb86590dca173435683772f9a379a004c6510c96002435b4143800a030c1eb86570cb21b9432581532ba206d46b986b30d5e307c1bb95ed093616940a141b5800a03040a995d101860f5c32886570cb21b942e6864b0ba606d435c837707b60c6c71b849b110d078603a8560836b054cae880050242003c06186510cb21b942e786ad036a0ddc754960d0b4a168c15f846b09ae0a9c27d8c1711aa3d9c79c83b51e4506d60a995d11e7d062e06183d70cae192c73f41539dca00120a1c64b0cae030c1eb84970b9a3b3c74d8ee70fe633cc7654125800a1da477241219d9e05a474d407b89f6325a004ccdb0d75001600481f3000a16bc3b4800903e6073c66e807b01fa52ecc22407b8182002466e81f3062601ec00481f3039e3374060812505fa38c437f4005801207cc1898cdd0182001403dc103306e0b4a002c00903e6073c44b8cdd0182031400282fd1c6201ec09087512b42357c3744121801233740f981cf000a38c43b4807b92fe6112002c009062653ac0f980ab2c6a073c0e6889719ba030406281430b6201ec3a8984505be561418282812f0a080c002407b8d060c4ca7581f3015658d4b7480c51f2e2dc48d3807b1cea1b8436f8fe903160c6cc82961b0a62048492441438ed200240a187252b55050e0048cdd03e6) (q (ReplayFast.packedGroup 6 0x2b1a32cc3af06e5195e1cc828281cb35a40728aa30b4a35ac3b48385247a001493640e581ca07cc2d28aa30ca300248bc40e59ad62a8c1c2958d1172200c456936501ca0f041a28cec8c97001430740e580020b7c6b282c5129a4c54ac2880f1a9d028ea6080a301c9141e27593570ade56942834641912e0022307c0090002073c0e195228c1747844de4605a01639b22fec3971615030e3378555123900fe13f80c3044200fa242c48508ee0bd2006c0ed094a00322f9c6ed2d6117b612a91928a5355fc29443578cf60d5a2f3c0c52f390a9ebfa95e3054d179631a86b48bb3171437e809a8ba719a43338bd88147028c17a45d1950629c41cb95808b9f27740d145cd813e4e8a2d9d04307d905560aa8030891303eca24400f801e122225ec00f0979142600785088b53003c3ae45a7801e1a5a2cbc00f195115ee0078bd6828b003c0a244c3801e130a2b5c00f30a1159e00790448acb003c6514009801e0022113c00f044d158600798888a8b003c2a24349801e0d22234c00f08d10276007809c8aaf003c60d447b801e11ea2aac00f0d39150e0078f248a7f003c7f44529801e551a28cc00f2ec10b2e00782ca8a2b003c7254149801e05221fbc00f07ed144600794d88a03003ccaa40df801e037a266c00f29550abe00782ae80c7003c0314497801e17ca249c00f20311236007989a8917003c4c74481801e4e8223fc00f23ad107600789248823003cba043e9801e0fa2206c00f2ea10fbe007974e87db003c52b43b7801e155a1d8c00f2ac50e6e007966a8717003cb2f4367801e22821b2c00f25dd02ee00780ba869b003c9634347801e4baa190c00f11550bd6007865c85b7003c37442b7831260da156c18f0a410a4e59f82d7166d0a36062821b12d50a2e1e2840a845f063c1c2839d045e4bfa112c66d2fa1087e1cd967e842b1c2438a8a988423193c32a86b4840b0fbc110420395360de40c641e185921b2c54e41d98cd2199c52041cbad062bba0dbc70b069a187c39541938e121bb4947979483170e14bf3415384c639d20a1d14f219a06dc8074131870a5fb2096c131039504965fc853e804700a40114121b16623ea07fd9331129034e36d8204819311dc7cf40c386d20d92054c4290715026e38d87ec8047008c49c407b88561032008d6e30d71003e07f800f0ca2192c03d8a6d002101ee00780ff1ba24fd2007c00f01fe030c1eb809b1ce202a4718800f1f22030c1eb8e6b1ce211ac7c380ff0cae192c2e785d11d22140c0b78cf9083a3de403d86b301a60324425809729b902a606183d7001e02a204dc00f0bca03fc061812d1f22026c7588e59024211bc7188f808137003c7c880c31f0e179407f8e910a06026c0928e5908de3e04082963b206e5e92096c00f0bca03fc6e8812d1d2259646ae813903f104b600781251cb2030c096846f0faa3e02096c00f1f0e030c28181251cb237442f280ff0dba1b8c6ac8aa10af6069c0d08f5b1d8a00144988564824b56ac07f4121801e179407f97051d8a357406183d70b9a1e940d28f5b1de20c3481b8d631af903fe0078ede81a7003c06188d50d66096479440a98faa39c204dc5cd0b9e356a03dcf95001f01ec44b800e80f7003c03d81e100a6014402786dd0dc6173c2b58b8905b62be44e5407b8152003c00f807b051a026a054c00f0b9a173c47b88f511da23c405486ed298a1c2c30d856d2d5d026e00786590dca00140a9809a81533bbc0f08053009e17342e788e111ea23b4478861b082101ee00781e100ea194432580d32c4e02a4002807b0d7102a60268053142607842e685cf11ea23b447880a911bd034e069800f03c201c4328864b1dde1ae407f95d12d9e0a2a07fc04d00a6284c038807300ea030c1eb85cf000a322c6b988e111e2239c46f88dd042a21d2069c00f03c2034a054c61b0f41003e054800f2dc603fa054c00f01fe38c432581250525003e09080ff001e030c1eb86570c96169424d86b3316a1b946b9831b14da02a2090c0ff001e194432c85a514da2e7a007c0ff001e1b743288121024a37243b4814303e5049617a80fe824319443258ea905ea1ae207fc00f1dc102a66e580c307ae3d246f5812c810f041c043407b8dca17342e980c12bc60c72007c00f0ca2196403d81f3183e5b7c52c40878892261a03dc00f119201ec007818b0ca2196432595ed02421ad203dc00f1c36021c97986af1dc9003e007807b1c62352c17a807b9dca01ecae8899480f7003c328864b00f63cd4b13407b8c96194400780ff0d7212347728005018657440c9812503b208440548ea9040616942d1846b00f5076636e86e30b9a1b5c186821f010a39320c9d5d12e860ada07fcee5001e1ab407f865902435744c2240ff81860f5c32b864b0b4a1e0c24d400f9d7e003a008d3b10d71003e008800f0dca17342e981210632089407f4121801e00440ec80ff8c96194435c8ea90325004600782ad0b9a173c22697452db1003e15687f106423c9c00280c30076173c1a380ff0b4a168cb96846b09f6003c090938906ce4adcb65947b11aa004479c8e0f1d190d9e9c48121001e02a44f68ee281ff0ab419083470fe23c9c00280c300761b7432886e30dca192c36b86b901fe3aa400781212712255c4b4808d1e5e2664235877d0f1602d472243479b92030c1eb86510b9a) (ReplayFast.packedGroup 6 0x21842de95ea88a7244ca91410fb206043a21fc34b07750c8e3778af6852f03144c482da842731dc5d1838d139d036e572902f15b1035622980d5087e036c00c40d58b4a0a541d5843f2d6a1b8436a85b10d1e5d64c2d988501aa63ec4cd40d586aa487c14a83552496470c14b829d06461abc81c80d505a658fc1328fb309da465c06c8bcd042634ea21fc5b107565ad4347985b310a10fc229801b0b4a036c23684e70956141c14bd24b23860a5c8f945078e0e0e1429c88b5116622b445b8825106e4d943bb87bb0a0e03946338c3318de2e743338ba131d656c41eb8c59025230e2283c507186a31dc1a286ed2a5d141ea1394a9188d12ae06d84ab143d139e06d97f525e6139a06dc45301b512ae34798850b620eac21f845303b21694b5a87070dbe1b54c2d829508da12ac273c4530b6212fe2d291788957006c17481b12c6a0c4cb7494eb095612fc295852f24fe38c409e96e3132e3c7225fcacb148a2a343768393050512ae37b966f1166204c41f8fdd242e49148df83231522141c5474453875616c4c2d868f310a17ea21fc3ab0b621a3cc2d98850bf610fc57387370756294cc2d8afd15362abc22b866b0a7a287c06dd31501b616c41d5975930b61a3cc4286b30b4a378cb749178887f0eac2d8868f30b6621439483290b4a10fc2298fe1097e02c45d284ab183912fe2d28c491b0612ae1a2931522f262d490f445399ee4dd45e7443f8b4a0a54255846d0b8e19e421f8d2b19ee2f3c39b845708a510fe116843e895738647018d7f183213ac255446d84860c4c8bc443f872646da06ccbb7199a0364653843f19ca338c13b8881070622dc4e78777198a311459d956b254e309ca1a8cb0887f10fc5418001070203040f99140887f03641bc8ce30a7222b493c88ba81b30e3c2c789790ce633943418ce3087e2cecab580d9184d10fe0008a82875b14942488eb0861707cc89942bf83e6002215cc0c11bfe0d54144c1f3225d09e6a7095a904ab1c7c1cd42358d361544a84407d945e09545c68b17070209e413b837d168a0d143878b8b00fa24b43768b39116a22cc36980c5106e2cb439583a90c321f5c5c3861b170a13b419f9443046909e60f98009145d09565178b1704ee2e2c1c686ed289e22b493c8471168908de93c9580846b0f5c10689b116a901f613b837b171624b445987e900fa0c2c5c241a7803628ba0a6c6d51f69033e6048134818f10d4b28406d8512069c5064061860e5a5a02dc37b06fe2c7a003d121000e07ca009c601097e58e2003d12103621c9485291f7038607340e790d5203e47a4088800723460ae414e832f00261e5c3d687cf1fde5bc406391d120c6462418380198002287a009c1b10e4a42948fb81cd038643540e791e90026001c8d1801923e2060c80f829d0a6e5bec755975723dd0066197901f053a14dc0b5853b029a47b43d887af0fa61e64b7d80611d5608d48f785f72c39001e8fb81cf039a006411b80130a6e001c02d962f23e1016e0098725214a14ec8f6874b23ee073c0e6801900b64bdcbbe86b6800f006414a80130e4a42948fb81c321aa073480f81cf008e1d2c0d88425000e47c429d91ed087a110421d91ef23f247ac755803b2df61e5caf9961523a209541d6918904f20afa003d1f7039e07343a581c321aa407c8f48449088a10fc8f791eb23da0f14bd8800680331d2c11e91f70386073c1824013a3ee070c86a81cd203e025439290a50222073c8f481b1003247c401e87af0f3201b48f78eab00265cf4b7d80cf23da468c14a84a30c0647dc0e190d503621c948528111003247c401e87af0f32073480f806d23de3aac0e791e9012a5cf48d196fb052a47e4b8991e1231101b68fb81b10386435400c806d23e1006639290a523ee070c0e791e9039a407c3a581b103061b3400c810509cd00660d891f70386073436690d5039e1c94852874b23de11b402985472c263f242c691eb08de039400c98448b1b151c385858d0f2e3bf4831446da3ee07348f78eab0e4a42940e1901f036247b43cd875908523b6c23646cd8892111421f879a89cf36d404591a305720a744a3406d8e4a4294088803d0f561e7c08281892c7638c48e8806d20c61b343c484e723c51d6642981cd23ed1d2e189912088db11b483146ff8972037a036c6ff00d91c960f981c923ed1c460ba8e2a837b112c4fe411d823a06f4a7040898112091c20d83c318991c2eb819495203e3aac25197348a1b12cca4a42098412636c28646ff9d5247d237ec10b2c4a0bbcc9446e984de2542372cbe70cc224d45c046e3a4ca001491a46dd8e2a54ea36bd83d27d51b061c0837b080e2a12352c66f0d0a125c9f346939e8e0d8c4fc414d82220cbc0a6468d8d261a3497a46a18902067a34ecf851b291a6e1cd93ac8c17097c3054389986e22320cac38903291a663db892c8d2f013c9ff465d8736058a1becc7d06fa2fb21ffc5af00350df66ed838306fa31741648277125a22e440186cb1a190df61be8d0d0cba37741bc8f7704ed0df61ff8ac7000232e468681f306760df405e465d87fe19745b781f307520ffc65c8d0d06760e54abc43ffae220b7c13b8ddb07fe3774c308379158e5c8c00288b92a9a200c38f8d0d003660ac5b743ff8e861da46ed8277158e373c2d1819316de0e9c1ff924c8d2b1144280465d8002))) (q (ReplayFast.packedGroup 6 0x58ec3da945d1cea013a038c0c5288614ac01f848480a7007c35682df0cde120c23c856707aa0a0413f80310b4604ecaf4963f2c56343a01fc01f018a0a0413f867f027614bcb1f8c65007d0146140827b31f64e8c027c58b06fa08fc6309264801f19bc341804f00a2014c007807110cd003e029804f0d060144337800f00e30d8417a847922f9003e00f805300a2137c27084d7009e1a0c16f866f233a469c03886df014a01d404581250b265ae40908369001e5814242884e824b27446c7990480eb021403a40a580a2467426b85b480eb3e5cb0e82df0362049403a817706020484007819b014904960d882df061a5ae409e81390b460294090c4fd03c5029600f853f08d60da4b0684851d5e090c14a8fe302ae40ea03ac6df05be0c6c03a8369001e074c2428c390b16061a03ac01f05be0ddc18284fd050208840f1892b02a9014e00f805109be138416f86830626262c0f98e312c7631141d5875f0636219c7cb86df19ba587442f830512560882028c6830cde1aec35a826d00a2040c169904307524e2c9b7847f1f2e1ed40e1887f29d6054c161405185be031403a8051068e4df2028c6830cde1ad403a844d0d7609b402780a500a20eac1d4836100a6287c23f8a2d144e28dc3238a1c80a3007c341866f0d6a113435d826d092e219c7cb858b2f2e014431a87eb2fea0a3424d83f912b5029603883a92fea164a03ac04f05be19bc341917f22fa03fc03a80a500e103fe38f83b10b4501d6027917f0cde1a0c03a80a587560d84a8282f480eb013c8be917f0cde1a0c35d86b504da03148d38f970dbe01442d896390b461fac29896b9060644cca39807395b20d1454740518cde125c0284071800a219a029c3a906c20d8cae197f508fe05840f78b18809f007c16f80c50cde1a0c027807100a5013e00f868305be0314337804f00e34f0438f84cd12fa01be27b86a0809f007c34193e70cde1adc35d844b009e219c8d38f972b125a0c36f9639090258340379745125600c40cd8be4809f007c34193e70cde1adc35d844b09c20b7cc3080c5075604847b8804f258258e4037826f29d62af4ba2892b22fa165c1b6812680df007c22582df0cde0c6418b82692c363e3c31a89a90272086c018853f09020a0473b404f8dbe013c9c04053803e0b7cc3086830cde014cb2e8375024a5fd4153865b2d9e14f418b826505a63e3ca8d961b0d69014e02980c50cde1a0c240806f0e3a1452037c6830cde0db417a846109020b7cc30801f0cde5fd4b678319062e045c132803105a63e3c10d80830bc9014e341930d2b1202948d386df2d063e5c43382df30c201bc2d8805280df0294a12968305be19bc2bd8053803e0a9cbfa98152d9e108418c892b1fd501462bd85b4809f19bc2da950527ce150c23f85010502013c1b094251f2e15ea027c47f04fe03fcc88844127ce19bc027871d0d4a15ea027c2df018a505c29e82a6809b40bc2cd845701c900862e7917c803f225c11d800904c6014411d801f0042067c236804d009e07ac3b4954280a30134027867900a201f458c80090475014633c846d04c608ec038806f009a013c039807509ba01441c880091632248448d86ed269219a447e40518cf201340278b47120601bc11d80530012014449b868b0ac60ddca5d903280a3246c0388051009e01d448685930aea18b485d832f23811376131867908da01c4037805300a20134027807300ea13745a38921122e240c30985bd0d0220e438a891b0c32245448686610be5137611d82630cf211b4038806f00a60144026804f00e601d41c8800916321cc449089171236184c34088390dda186448695e711b111b6320807100de07e45f786970d12014c026804f0b1a079458c84dd00fa245c48d857524ae24242a8846d12211636010801f009a013c723819e815702ac03e4263809a013c44b86410b1a098c48f458d93e216340268641112e013c0f297c5074e286c4c9871503120e44029804f12ba629c4f188c5315a1ddc2e089d50ada158a2c6c641112e0144026804f0d1236445f786030b1a180488246418c8208ea345c23b00e2014c0278075001216542b146798476013c026800903c919ce34182f489bb013402784dc8c5b014c0279243216a14ec92346038b5e1a5a2dec05300a216f22f9c5750be518064f889d50aea28522dec62d0c2516364ae8a05045a264a139c2730df515465ea890489bb079458c890c847708ec47b44cb8cf620a2262c5752035098e9f48b18847708ec47c826311e21dec45f937710da2f5446f88e5266619a44694263847623e434088f510721bb447094ad11c908ee131823b00e201bc0fc804d009e391a131c8e704761a24478826311c21c5c2d888e511be101447a8575156508ee038806f03f2233c9f4804d009e08ea131c07100de07e4010801f009a013c62288cf033e08ee5a38d932ba22c6206bd561089a4d0c13187210d161f4411d98d902f2022c26284cb2f52035c47944c5847663640bc95610e421a2c3e8844d2686098c26e808a8477558427797b709de13dc9a187210d161f4403f81830b1a131426595370c9a257c11d83670aa2163e06a87688b1b13bcab0930b0d5a15462cf917c8a7b18b4c024507868a0cec06c44e78aea13ac3798f45113512aea13873708ae09cc981446d8aea509c42b9365107e) (q (ReplayFast.packedGroup 6 0x20943f486d111620f5c19f948b0a5a28c406281290bae0bdc51042a184c628dca218a3100fa531445b877725e218e214bd37d145652cc5198263056a289c202829724be49c493f82a0856b28dc3828a25146a4df451582a7a87e28b2150c33f1f090a5e5158a33144e58e49bd4263946e28a437b826314564e0c5168a2727b6216c45b94af1439098e5148a350ae228dc37b8a232a9208fe44e9377125a287211dd42728be4a0a00fc01f052d072e00f81ca810f007c0434043803e010a11cc01f054107ee00f8bb483df007c31941eb803e409a0f1c01f1f75074e00f8e60833f007c1764187803e0ad2049c01f0125055e00f889882ab007c55e4153803e5caa093c01f1309049600f89828243007c4c0410f803e25f207ac01f12e5029600f896c8117007c4b24071803e258a037c01f12bd014600f895a809f007c4ac403f803e4b92018c01f0061004600f808a8007007c00780030eae1d4420e866f0022013c01f82df03e60c4c66e81cd133a548c1bb9027000a196c74e85a3143e29bc169823e809f007c1be898308fe006c2da403f803e003c00180090cde1d5c3a8841d00221394341803f130613c481384f304fa11fc17a8189090200c41bc845108d2013c038806f014a296c028885b14861f6456040a595222924573892d0dda61ca028c70d14b6215c41f883706ba57ac028840130be186446c832d064501be5728af5160201bc52840719fca15d45728af5160201be55f86651a71013e5688adb009e2ad2028cafd15c6013e7849686807f19bc00780030eae1d44008804f0b1600fa027c01f0cde003c00187570ea2107400882df018a1a0c2d885a3009e01444ce83770502054c1e684f90736078c07a93a3111101462b083e907a5013e00f866f001e000c3ab8751083a004416f868330c25a0c1b8827d13ca2344240891302a63a84b0d898c807f003c001866f0eae1d4420e801105be031460185b509ae11fc01f837107d2005a01fc0c50a52168c01f8e57229a282cae785db2415004600f841d0d06311403780428007007c16f80c50cde1a0c00193512a9a013c00895cf2bba4ae41b393f100a225b41d88f0b312601c400f800f00225774001841d00a213d416f83b1018a553408783fb09ee1a0c337896d05ea256c9a887672b9e0d9c9f892b9009e0ba405286172ff6082c2a286e914121ab4357830102ca450488f8d991b8e3ee482c857700da092c88440a5803e0df4ae792b92bba0e4416f80c523c208e4af292e506c603fc58c874d146228a45118a270dca28da028c01f0d06000c3b393510cde553400895cf06ce4fc495c95dd009e107416f80c500a25e6420d86170c5e617c7d091e125ca1864af28363013a2c643498d9480a319bc20e95cf2572540c02880a5187e0d9c090836d06c25fcc58c85db1842168c50f911d206a0a648df4121987e19bcae7836725721074062812707d20482052c01f05be260c27982f512b6082c180978e80a3573c95c805100e30e2c8bc4051ab9e52ea008c04f00065534341876726a20044028807127e25bac1944071814a1074062866f014604941b2812700e20f340a9c5a3093d049e33783d305e904962c5892703e60d8c090cb190bb65f2a052c01f083a19bc4c184f308fe0bd44ad81f30146118c2348fbf16321a7405281210582142c04e8aba824345e45cf8692814b07cc05240518022000caa686830ece10749a882df0cde5e64038847f05ea014438191e103e60c6c052c51322f101c600f82df018a0a0413f836100620d9418c4051818a19bc34182f51d421c0c1b28e788023000c341935105be0ec40f98010809f000c341935105be031432e8279076200462d191788007003c16f80c50d061b7c38f87530e3a013c02885fb00060044052831b02420b049fa82351c5e05e403841218cde14c420b89d72c36181417a40a5ab9e5aa40bb8d1d2c7601c627e8e408023000c028804f001e1d4c38e871f0dbe0b7c062866f0d060044aee8c3f082e275c038850105ea5d14b4182a71cd90046001800f0ea61c7438f80510bf61b7c3378683124e01c4397801f0006003c38f86830cde1b7c3a98051124e01c4160801127ea304c28b963f0e3a0b7c18d92b7009e26a442f848128420da46ec8e3f0d5e0b4ca9a82c303f602948a98c0d22d641647dc91092136042c32140a5814a37b464a40a588fa4242038c01f05be0314298841707d6158442f4003803e0144008800f0ea61c7438f85fb009e0b7c33786830e865ae428d813d0a4a01c401780272d0609fc23497c308460c0c186838b036227d410580030d72113c16892b2800762e43579611052a1094b748b6b1b4e02946ef80030efe04843f383a48243444c75d82cc814b453c03ad12f064a426a038c01f027619bc029834908221ae4b1c867e80a7007c292813b15fd00fea5d964a80230144007871f0d061d4c027871d0bf6031433b801105824fd48bc4011803e1b7c16f80c50cde14ac29783f507e204ec01f827d05ea0c344ad820b2c2200448bc4051803e013c00787530e3a0b7c337868300a20bd4c2285a308c645e4bc2831303e65ba4b828f01093253ac0cd8f8313190146027866f0b460a0432d849d2f0a45e2027c00f0ea61c7438f86df0d06135c35686b309be108402991792efe01c402884e10d66135cc2283131c62) (ReplayFast.packedGroup 6 0x3bb20abc4f710a201041f787212c35047e08e8ed0821b3d740e48ed0809301247aa81791dd23d6204bd2df1eb101260248ed081170f2425a964f2efa1824103940705e9019604a876a8093110c02e8f1b00aa172c2e481751316047408282471d820194ad494e12a5214dc0128109023e3a2401b808b1e62061c4aa8f611e0a10e402480971cde03ac04a9272812f172c25b84551e9d022e7448025048e171c2e2808b1ec209a40de8eed1e0a0bbcb10829505320374737408b9d12009429b84430b92171c21c810d10f621f440a87c1081605b47a78f591dda122c24185ea80cb0474760824702ea017478d85cb0b8e071c0e28f4b1cde03ac14d81f10f2e1f3c40c82311e0a09847fc8f31021a3d8202ec05d0d663d8a02ec05d1da1017e2928f5880bb32fc79885c70b8a025c7aa844502ae022c0328f610dce09947828eed00ba5424b5c81c7038a3a247a58e6f05de0a74b10405d8072171c2e2805d00be298440e4097820605d465f8f311ea601542e585c7086a05bc17880111e0a091c136826500923d84776810d007221ec40f87f700d61e1c11980ed0462393c7378295012e071406e416f886a05d42e485c7088e10ec7b08f4f021a21ec40a840b0a6e321c7ae416d8b9617141778218821b171c2e2872704b610e431340678b92171428183e680cb097c045405f8a9e3d3c025805500ba10b41a9405d8b92171c29b854f1e9e10b420540578496093c78d81571ec10156768806700ca17242e28055023a3a940b381691d123cc4b8282f709f61f243fc83fe80ab0154798817102da05a47aa8e891d4a26ec7ae40559d820154744835502ce3a940b78f55021a017c02e805700ca172c2e485c505d2031411a81b1038e07147a58e6f012a1db43b887950f8e07c4b9e8219052a3c148f08eec80ab019c2e485c7080a205c02a8ea52d7240b429b80c505f6102c1db8f4e80ab017402b806700ca05942e585c90b8a05ac0888f552e920ae43df87c90ed61fe404a80911cde393c07b975b08d60f947a6851f088a592402a8010880b019c03285c90b8a1f043e582b9205a27dc75284fb07ff05ac1f38f550a3e3d3215cc5cb0b8a0ba418382b885ef172c2e2992d10d20ba415cc2191dd9090638f8568834f31141be84ef0e3e005420e82b8802b00545788a4b034e2bcc13b82f71259069e0d38a1f04f6292c56f8af10752611413b8189125a22b49b2824115a650d42908ab885776184337809284832b7c0d38a1f15e250fc52d8695154d069e57882770dda0904549401580fa069c00a85ad15720ffc5798af104ee2e3c15d88be802b069c578840515e62a4c38a8397002a09dc3768411070e2bb433a9897149510465498277068a10143b48355244510160d38c4500f91006bbd8a9c87f7613c08943f98ce20d221f8cac12ac22bf21f5c5750dda14dc1f583792b1a22cc41b954915390fae1f5838314a90fae3b49239153a30fc36741cb93ca072a1f4c5b722fd0f5651e834b14a10f36652912c81c307b40f380f701c10e9627982e705b50e6e2838a990a0e0d2c538436587023dda1aec0c122810d2622f8510865f5aaca849172865714dc2ba91772a124272194c3450aea44cc61f9176861f1bb418743238dda15d4a14430f861e5112180c6ed2d4e52ba17bd2fb29710bb61be8fdd10450b6626886c485a30e641dd42b592fe08e469942a786960a860f980bc85070a0c1508dd685070ad462d82a71baa0cac6228b6d07320a0c5f54297852e297a15acac50542375c16882d9056a2db434883a903e600143b393710e3e342c6e082dda38e5aaa16cc0c126cd0b4615a8b6d0542375c1d480c505be5614153871f01fe0fa4aa681f32b36142474042b58542375cc2782a79b820a9c6e942a1958a374c150838117d50a9e29b88e91baa1bb46859549113a4ddca578bea85433ddc685429790e21ff20f5c5a31f15035e20c80d6832f195432780fb06cd044e51b81131472065c456927908e2288a0cbc8811439044e150823f032e044c3ab81eb2a9a287a0f5ca1d146e28d449688b910060b243658a22832f01f450e8a370e3e28d45158a230dda15d4c39944e822701f451b8a1d0cd20a5cb9285ab145a28ac4e7873f144a22cc40981131452168c37b8dc507ae33e2089c2972e4a16ac0898a33146e2874334807d145a1cfc459883f145628d46ca87c32bd5044e14b97250b5628ac5168a37143a19a439f88b309d61ccc08998070dda28d2089c2972e4a16ac5158a37143a19a4516873f115a4d94441845d08b613ac2cc81130312232c466819703d60b6420e8a20852f289c51b8a1d0cd20a5c51482dd14590a5e14b8a27143a28dc51a892d116a20940018a370dda01f450e8669144a0a9ca1488b1145615b41eb8a1707610a5e5138a37143a288494a88ad26ca28b422c86470b36287c0c486208523120428a423f943a0a5c11f8a37145a16ac5158881115a4d948178189110618fc32288b50fc61f7433482b5054211ac251936f1446287c1c982c905210a861508a36856b0a5c11f8a370b5628ac5168a25139e0a861c18a1c84c71bb442c423f946e098c30c8a350dda08fcbbd8a22847f28dc11f8a3484c70a845128263145628d4153c2a7146d098e51b82a1144a199c513826300fa16945168a3517d2543c93786ed0ada22d445987272d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x45140e496032a5241ca097c11d21c20244091810d240645140ba81c904ae096ca94808f23c6490408081272465047608e9144824745140e4952920e6438474b811f81fa0ac2086d1450392575c04092b8820348b4c4c8748811f480c129808f232502e617480c0812f10d40339601246501ae0b5853b245a49042168035008e025c8f1810109fe26dc40487f9102a3be449785f70bf2187c25191b5017201aa080c047248248b429d816b012e478c2b6842d02022054423858729b662d48a24101812e478c21680351df224bc2fb85f90c36187425191b52afa02e6a8c80e92051025e216803501de09643be87732afa1f2c40a84ff0c363be2047d203049a096c8da8a012481016602580592e0648c2043c2e3062d01ee2f083da80cf10ac2189231079248b2032cdb72c05017e1fa805f00fe61dca5d847e80c319c438083f52ce201841e3405f8ce21c041fa9671078e017c030ca1908fd017e1fa867128861c04b38805f08961364008405fa88618c41fa867130ea0f1c10d805f0e0259c400880b903f619c4c3a966908be0b043fd872880bf017c338870107ea59c41e3845f0a26146c1f9987709ae1a14394966900c2131c0f789a71c5202e49f2821b2bd20bfc018841505b61d44391406180fe04f43bc92ba80bf0fd467c405582f60042024c02f040900ee2d384ec80733b440f981b100923a940328e89021601547aa805f007a1eac03385c70072128c03d8f4f09663d7201cc5c90b96012475280651d12042c01c80470eda00ec7a680670886280c727808f1eb239bc24191d880ab019c03080551cde00ec7a68f3b09063d62030c06700aa39bc25c8f5c80ab17242e580491d4a0194744810b0072011c0918e4f011e1db43d587950ed6025c7a7806700aa0404086888d2de224a429b8403052a134c123822b1e0a08f48f080271dda01841298f1b010e3cc2086c067036259d476841018b92172c0248ea500ca3a240858039008e048c727808f0eda205c04b8f4f00ce171c20785372efe3b4204bc03b1e9a025c033406580ce00ec7a680650a963d62056c1b10dfd017e29b806700763d3402480ad1d4900e601d8f4d006e3a2402f8038815b14ec7ae850d1e9d00e601d8f4d00ce00dc74480391dda00d472780ad1eaa040424385c7035e110c0248ea513f6087480482a51e9e00fc5e48f610a763cc439389cc815b0404221817f0a3e087400840679da2019c7aa803b1e9a02b428b8f58815b00ec7a680671eaa060cc4a40679da212c47688f5300763d340248ea5008e01542e585c9015a3a247ac8d770a4a0eb4b2c8ec11c9e042401a80910eda04343d58e6f029e019c7ae410d81da00ec7a680491d4a011c02a85cb0b921db408f87ab094612940a78f4f0a6e5252056c03b1e9a01247528047006e042c7ae80ad0a6e14ec0338f4f1cde525407684a3023e023c04a810d1c9d047e2e585c9141d02b67ae80491d4a042c01b843500763d3402385cb0b92171c4468a6b0f563d3c3b6808d1eb25e4c727808f012239bc4a18ec080cf00ec7a680491d4a14dc29d97031e9d019601d805f1e9900ee01d80651eaa17142e48431023d0176b8e964300b9019601d85c90b8a04bc7a984491da2060c03280ad07cd01960978f5308923b440c181050022091c0328e890866109c0338f611e9e1f3411c89230f823cc40b68eec825f17242e2803b085e0f942378e4f024758a476840658b8a172401d80651ec210cc08fc3e709f60f9423585a11eb101960bf8065023e3d4c2e285c9007604fc1f3411f8b8a172401d806507ce13ec1f2846b08de393c7588ed080cb11340bf85cb0b8a01a421784271ea63d3c0938f1b1da2019c08287cd0022248c3e08eed0432085c17482870246393a01dc03b1da1018612b824b04b209447988f051ec23bb40978201063e164430382f9009e0b6a02ec53b1df1015e29b80aa807720443e9803b00ce017427d80571eaa140c744817b2c0a047c760405790221f4c03387f9101200ec0248ea5008e01542e585c900ca039c08180f701fa01ac78d8e6f1c9e015c12b8251011e3c147988eed0ed601840858e8880cb202401d8f5d00ca619209fc4fb1a0d019e0248ea50b8e10c42178433084e3d547a98f611e9e060c08281bd0472248c7828f3104923bb202ec7f90f4e202440a803b00923a9402385cb0b92171c02e8e890216178c3b580671d8204fc727808f1cde1ed407b84a308123d3cb848f5c827f01743fc87a700923a9474485e30b9200ec40480470b96042c3b58067021b18ac76040679d12068404a806680bb202401d80491d4a011c2e585c900ba042408b876b021a3b0208fc80900923a9402385cb0b9204443b5810d812a0244033ce6f2cd2393a02ec03b02f61fe4404813f1eba0174032c0491d4a011c2e585c9038607347608e6f0222019202ec0491d4a011c02a887f181e039c78d806b04ae094479883071dd901267ae8ed102ea01247a685c70392077ca9495a90be23d3c74485371eaa10ac145972700cd0126768811f1d820434a948e8900ba3c6c0ba95a929c200b4015802500923d840ab816f1e62074c3e295ff0f463bb401992bd1c9d012608695a90a6e05d402e8f1b00923d4c2e485c70b8a096421b862510f620547ae840b03be3d3a0b7c025005600b474481571e62074c12b816d2bfe) (ReplayFast.packedGroup 6 0x5c839810b02ce011c08284e308d600cc29b8573292a106cb0e84bb245a0f0c3408089189a0f8c00887f903021e9c901813704b60ba49ef8227248100ce035802d2162005c8398033096232ea019c10500d600b4858801720e6042c0b3804700ce00cc04181c32572480c12b825b00ba478a032c069001a48e401690b1002e41cc0858167008e10ac91f806b010645140828065245a022c046846b01721572046c10509c6183c9b0408b801a48e401690b10a7610ac00b90730216059c159965b019e11ac31198bb248101ae006801709f662642a5923c80d302d4016800d247242c403492310a76128c00b907300d64514082923f0216059c023808300ca48b449788170f3e04d405c813680d7003491c842b246201a6259923e8097012c91f40658886025a025c057001a48e400b9073005a42c40258425086a15cc2bc923300ce02b465d404b809648c40349233228a073466e80f721c2023425196691fb201ac0328057001a48e400b9073005a42c404b810b02ce00dc02381a101225bb404583c30151023607b800d247200b4858801720e65374a538029011a3f6474b810100d6022c04bc247011e0604008408b8216059c01b80472c2a0662035c0f726bd01a60069239005a42c400b84b9228a0734a5386ff1fb2110c225989900d5012e8a2804b098203dc18481cd12865374a028fd92b4e43840508069087a1bfa034c02d2162005c839810b02ce011c919923d00ca1a3417a848f2eee119c27d85df0bd20434b764065801a00b4858801720e6059c916989908de019202bc00d247200b4858801500d248fc29d923100ae012e8a2801720e60c244a1804a80af00b491f9145205242c403c806900ae0052034c015001a48e401690b1002e41cc085816700ce01a40458247016a1614424879f026e0ba4534914481170054033800d247200b4858801720e6059c01b8047041101a600a8067001a48e401690b1002e41cc0b38037008e0824901800d247200b4858801720e6059c047922d3132161442388490f521e7c69f833d2cc5019e0069239005a42c400b90730216059c0348435086210e42158067246648b49209231004208e4901808b02a21ec43d587f50f3e025c9ef8ec70afe0d4204bd73f1b02120c1af408b805a42c4193808b236901e60dc8063af0e48a2006d23f012e01e40319233005a42c400b907302ce45140c18df92462039c81484a503e606c40e1800d21c202dc42640e7839a5da205bc341187e480a04bc079016a018c919802d2162005c839810b02ce011c0418429085e48c49168547012e162a03cc0792289020e01b96ed272203043d194ec80f3018c91980e701da61940e69028801b00b4858801720e6042c0b385370a8e053c91887af08520032031d3b1228900ce870801720e600cc4e0405d8d62490200bd145023e01748a2802d2162005c870806301ce040c07b80fd000e40a47ec81b3006a047491c816b086a04bc25184a52462525491680790f561ebc3c58799069e02dc16396fa80f3017400b90e100c6039c8a28103000e03dc81480fd1fb200d408e9239086a04bc2518083094a48c420d802f005a42c40d98081022200f403c96fb2e720a5411e91b480f3451403180fd1fb2017400b90e101ce040c00380f7205200d408e9239086a04bc25184a524625254916846f0106106c1e1802d216206cc1b587970f2a20343c580792ee615bc055412f805a42c40d981112e6a1e5c3d696152e3a096412592310247490497191b4823b018c0419627247904362f6924080c75b848a24017a28a018c8a28117325a48fcbc3801680bb45140f9914500ba018e0e1923e80bb48fc870805d246248f42ac8553005a42c4088810d245a018c91c84310a6e45140bd8145023a03142ab803d069a464c3d782fb24062aa4b12405da1c2017405ac4fb01690176086922d078a00b4858811100c648e4218816b0a6e451408e803d276e01743d587af0f661f2c40d880b00f20f9c497858708d6186c25184d1248248cc08298ba80c740ac031411f9c6248ca031c063247d04368a2810d0a3e11140bd8594821b48fc0868fd9247214dc8a28123023e04bc78390e0825f451401690b102f60444048803d0f5e1e64097942e823f48e4919923d086a149408f412fa28a05ec0e681cf205248a407489292e7a0a6c8da91e30206097c6da8d61088648c4b9d92328247451408e90e11aee48f208fc02d21624514b8290e1022200d491c816b0a6e05ec023923301e2047401e87af2722091c1ad808e823b451401690b1036206cc43f80f7205104368a283ad2479042600d807c816b168c91e40638a92018a04bc517247901663588d88805b00b491f404b9d2e4382019cea91d2d00b68a281c90be245140e4802d00663f640788d45246500b60168fd90067047c8a2402d821a480c91c8171023a048c870914502ea072401992310ab6025c28e89b9005a042483996012466012c032846f245a016404796ec809700d4901923902e213ecc4c80592e06023cbbb90290efa11aca064033823a43840488035021a480c91c8171024645140e4804b085604bc40293910efe1e343d187f7016a11ac09f84fb2a5241ccc4c80333036464c17482a507fa5a5cc6d92410baa46d42fc8626827f0434901923902e210ac01a804b025e4e443d1811d21c2)) (q (ReplayFast.packedGroup 6 0x26623c901d0c32100204bc0030126018437c8407012e026439e88b3117220dc40180a1871e018400a8a5107aa4a0c341809d148e287cc4282d1022502660498061252a22d43ee8097071e027450f956b2802044c04c83ab1076072a04ec6830575026600a8093080e025c030929511661fa441b88b910062a54047c0610df20b5c283819505e608341e38af525060a3cc3c808f15a9025e1c78093080e02563b4800c81272c040388b05002a024c04a8adb002a000c4498060812b294c0388b0509de1c7c20e80610d820e3c15340938126311456d409381aa2b04c878857106e000c941806081231bb413186bf0c32510c784408f87f6287a046c67d0cea19ec50f8ae3156e19bc968407180e2023451f808f143e2a44334933304f611fc545408f8cfa2a643769945327902360388715011a292452886ed251e4c940c4866f011e09ec34383490126290c1ba83791e21023e50f839f0e8e1b744618f0910ee510cc81861913dd023638a80710cd2023450f839f0e8e22fc9bb94c5295e1b0c376928715ca2bd422c8abf3206017a046c0710cd20e5c0468f9d15c9023699986dd1f3a1bd455f83f915e901c657380710016230446388371006023413d8b010e1219bc343850108fe024c2288479158207fc997818904060dd2046ca5300e2287c5808015011a2b6c54d8ae70016230441b88c310ee023c04888af2f122bf41c3806081232b9c00588c1106e1864393944315ee1994a31835707e1023e3798061070e2bf455580670c32510c57b408d8e721ddca54407180e22c041c88ae704f619bc343847f01262b041bb8189099501c61cf8a9a80df1c4c2758ac9115a1cfc31b863b2f65018606c806114ea01bc54387092e0e22fc9bb8a85125a28f2030c06f150e174454288bf26ee29ec29a94c5263229dc53f806114e501be06c807114f21c3454280150aea01bc53a8a7b04c6406c55986190bba2a02037ca85080e0e3c06a807114f2023400a81f30aea1a0c0488a77227a4504160963f1caa57443a8808f07665f0c1d2806f0ac902460388a79002a2a14a308a7a811b01c453c808d14e21c6c00a80d514ea024450f91870e3a036454084c514f502460388a79011a035453a8a7101222a0411688bd14f5024604683ab1f2d02365388015022601c453c814b03e60cac06c4071802a024453a8a7b0e3e1a0c06c8a85012a19bcc42811303e64c2453b84ef011a0bd404b8071011e133204bc1132a9a287c0519340812b29ec542809114ea29cc2688bdf26b90246bb783910122169406a81f304e902460488a84811f036400a86db0dd61c045428a7f0cc229eca6288ad116e4d943bb808f012a29cca1f8a790b564a9c53a409583122a14341866f012229d435f8a790b5e044c046958503e6317c2618a1f0eae5512048c47f01aa0234089408f8b3640bc22c8a790b5629d2046c27b147a55ac50f408b8c2e5e2c3084089837e07ca043c95324a6109c92c408381c61a141b3407ba6ca507203cc7150c5101ae235804c80d31aa42aa4037875600da019c6d90065019e3778b9a80cb0004098406388c259f202ec0d72d45015e39b863c8097493465a9220807b185462940378ec6070cac4402da9760272015c315028200acaf18086802f056c12a8160802759a4009803d2195004e0098e5b000a45e2009c013005a03dc0bd8d4c8027005c388802d0026005c8168303009600da00bc013006e00b401e805722e2017400b8fb680bb0984af04057806e004c0168057060609849f94057806e00f4025cb411e7d005e01680370026005c01e912d009642640888e57229a3fbc3d48169008e031c8b486b3007a3cfa025c253112243f201ec03d0059004e0168e5b01ee05ec04c804b006e004c155860a809700b472d80f7006e098408c92b92e02000418395e48027227c00981a51cce489201bc02d006e00f60bd820e806f00dc0168e5b002e00f484c8173022a07743b485690e3e057a01ec147000a079a01bc02d006e396c181912d061a43f4129910705d2005ca948e572132149c088893d08261ec446b87d30f8e07f4357917a806f00b401b902d06aa395c00083cc806f00dc0164017805a45f47f181a5002e00dc181817b25e63ae201bc17b01ee0262019c6df09de1032016cabb005a07344ff402d83e62aea009cfc71fb60ed47e7400da28a0034009902901da03a407592331fb2478c34f847a802759a40068fd901e248cc91f81cd09724d8406f400d8066480c02b800d2472004c2b7923f228a012c814802d2162005c839810b316a001c63f81b10386073c01e90e124521ebc04a829b16f100ce00b800d0026626402b92390ade00cc919923f086a451401690b120e6042c01b8339011e15340314013a28a00b4858801720e6042c0b3805d001a48e401690b100ca14ec9188537006648cc91f8435002e41cc0b38037008e1e8c9c8806724061bf4126825704b6464c8da91e324820804304890f002601ec93a82a305e9019e01690b1008e005c839803702ce003491c8033246610d43d1939100ca14ec9188537228a62d400382590496048a032c00d247248fc8a2804b205200b4858801720e6042c032879d0f5201e401e4065805a42c400b907302ce042c8a2805d826a04dc17481b4806748fc8a2805700d201ac0329231087a003491c802d2162) (q (ReplayFast.packedGroup 6 0x198a011c34b2fbe4a0a010d17d22fe168c00480930b49004616f802b006e004408380c70b661d547c54011806e00ec020802b0022008c16f80c51b1200846998375008e0c1c276804f001a001c8c090ff050a456a027c55f1f15011e6c496a905d217fc7c5800d000e4ecc8c0917720ba42747de82590872011c077806c8043010401b8d89007600ac00886a30092013c1838d8905be0ba47c5800d000e008482e90112d52427409987a30f1e01547de93b32999015607580b2809f00ec02080371b1209bc015801105be0c740f185bb22fd00ee02082df00aa035c699844b009e041415a850500760c5a027c05501ae0104699844b04fe0a04015801105be03146c495cf02aa09bc18e822130621c8c16d804f03d5015602082df04fa0dd40d4928a8093502407d848d010501060158768806f0b7c01b4031809200c201dc26900a900ae16f802b006f38c4282402b805600dc3a9827d0502196cb4195230ea21a9c35686b305be618438e86df0006004401d81970082136cae49329083d01067c680590062045c020835b063101667d184e30102573c2f380490b3e3cfa01dc0d513ca17347c683e0806f00dc0018f02806f0b7c01b97810a0900ae16f80c505b600ac090812504fa00ec9c0978705be000c06282db00560484092827d1e0600ee06286830d4e0a42015c0c505be0b6c3418003201200ac1d5827d2a465a0c3b0814911c6193c35695348057031416f82db002200ac327957f06e900ae00880c5005600ec0bb8518807700ac001859f1b7e45e40158011018a000c16f82db0b3e36fc80498610b6a148c00484af0ce609fc01d86ad0eae5eac229403ba34e16a49f5823e8057031416f82db000600444938317023613e41e983d10ce6035c0158f8d028100aec30819702ba4784ae4859f00560dc4ae8886a80570db4b828f3e8023008c16f80c50022000c62284cd01521c7c27a859f014a043c471802b124e54a401d867325b612b42d5856280770b7c0628011000602a438f810f11c6167cc30802b124e5c1405c86a71b1100aeae782672bba53ac27185ab22f100460088107020a020403b835b014d004603b82df0ed2004401d802b062e179cb67826f31a900ae3b480110076008c16f808506ea01dc9d7809f04fa00ac53394070ac612bcb4e402b84fa0ebc4a282df018a03244e982bd024e031cb67802a807702141f682df06ea09f403b8023128a0ebc9d782f5013e026406980cf0bcd00463b482df010a0dd413e8077004603140d481d103825f345bf856314ce10f40068059280e0044133826f22fa3ef418e803b0abe456c6d791808083045c02082670631035e16f8107018e410a024c0492a69021616f827b010a249c18b80b91c62029e3b48d88810b01dcb67864f0caa0d6c137992480ef0b7c0628077014a1c8413d876900fe021401180a702fa0604af297f31a66586c9fb8b7e814f01dc13d82df0ed2249c18b817b01ad01de03b82df06ea09f43b4802301be06a40e08b7f027a088c1d880a70669037e06f876e80ef0b7c1ba827d00ee05cc49340df85be0dd413e8769010a008c34397d90bce033c06f80e702e604e404f82bd0d560fdc190856281cf037c343831902ee027c15e86b107da0fdc2b18b772d39027eb06809f096e158a06fc6872686634c24486b10579033e13e82a904024adcc18822080470b7c6cd82df02fe0314011865b050209fc06f8d070276147c0cf402385be05fc22480c50046039c2c940238046033c3b740e781521652067c2df0046618406740d384c2097418b40cfacea39f47c5402385be0314067827d2a46072c32d80d302fe583c01180df8a8a5d5a069c0cf08920b7c0628319063a06141338011134a04142c98ebd01e9033e16f8d9b019e05fc1b6819b2762034c76b83ab2fb20b7c2c482e104161da418380d781723622069c0cf2c1e0b7c15795f1033606740e881d507565f640d880c50cbe00c476b854508ca26a4c8087692b9e041c4ba40cf88920b7c06283752cba196c1408d9b02fe165409d851f033e15142c940c784d621ca02cc2df062e0e9c05c8e9506ea0b7c18b80b9124e34cc71880588173041cb4c40b7943e087c1c98a9c816b1da465040ad8316044a054c4ef0999023e0c0808e81470afc08940a191662304a5140998c923e6a047c00103ed01e60f4814300f900aebd5802a80d301a452a80790126294c04c8a43011e1c041fa83c714a200540488a4709de133429982ff01a5026634197b5300203542d5802d03e600541608fe522e1023e0348a5514a61e44a6288b3117220dc4018a530006101c050406994a6024c034879107ea33e45218a510e12640c52794430c321bb45c785411182291c41b84ef293901a6049808f148633e41eb980108be29443848501011a287c034867d0e8a3c54461861910de51e43308a52811f19ec528993d117e4ddca628a52811b1a94c004079811e2ba45728a4900f2135c049845f26d22b84332808d07062b9a046c08d0c1a2b9a03ccae714922adc0478ae915ca1bb403c8a90811f292400a8ae715ca24b445988b90fd220dc401808e812f000c1c7409381262924573801515ca1bb4a5788b9100622cc41b87e900e22ba4047ca910706000c0474093812e01c40498a5516061bb4a5788b3106e22e440187690706026428081e1143d) (ReplayFast.packedGroup 6 0x18e03a8035007a15d4007871d0e3e1b7c1d580d5009e49942c5872f012e018c0e54075806a00f4057800f00ea1c7c0408003000102062ba81f3065e02b439e946d310d00f603a871d0e3e1b84040803d070a036c3a980e9012e000cc30836f06e20d5400098fb238e253a074c5a50101036e00680970b49020601e8075070a02bc007803501023014a1e923b012e2f72040c075007a02bcc5188b9100602041c99392810300f403a8385001e00d43708081031256141098c47012e48ea040c075007a02bcc5188b70f7622b49b280350dc240bc0fa8c77010235c201ec0af00ea1c7438f86e115f62944a5788b5115a1f8c9b2829f143e00f4ac240af80ea00d437686f901b2000c0578a51155a0e0c4e78ae4815f01d437686f901b2000c057800f006a1c7c07697af01b607cc16e8bb91f6d036e03a86ed0df2036406d800301da5ebc3a980af0dee003c01a871d0e3e1b7c36a80d51fc2492cbd2867701ee42f40748325187e487a07bd6b91c5e14ba076c0750dda1be406c80db00061d4c3a780af001e1c7c37083770026193c165924f03da5ae44ff40db815e003c43383ab309502be03a86ed0df20364025c0030b4900f60c480da801f00f43a885a5001e0304076403d8ea21c7c07d8005007a162c057403d8ea21d6c38f86e1007a56140868c3f1c5e012a01ec0fb000a1d443ad871d0e3e1b8401e837731f603dcc64403d8ea21d6c38e871f021a30fcb1f8e2f007904363a880350e3a1c7c0a6963724fe5ae47e140fb8ea21d6c370837119ba008207bc6df0daa5ae407b858b138e319207bd637015f0bb4933407581ee01d405781c30ea20082057c0f701aa01d43a8875b006a1c7438f86e12b0a0dc4002810b160215d4057835501f61cbc90e40af806a1c740018afd15ce294c50f80af155d042e1a28b0081f74824909839318a903de03a87510eb600d438f81f3292e0ca407b4075806a1c7c07a875300ea03ec2ba81018e3e040400183552f824864b1a912e820316948bc963524c903ee06a80350e3a2c0471a8e1d1b76000438c80031b0501d60f9914f01ee15d48b98c3f2a1201d207bc395172903d643383ab26b103be36a8113029642ec13c9172815f19ac2554035806a1c7c5fb80350e3a1c7c05780ef0006039400a8d1b1bee04ac63440ef806a1c7c09686c1071e006c15040af806a1c7c05780e5002a37ec68d827700360c3c03e40af8dc2020604b986080e7001400a40358e3e00d45ff871f006a38146908073015e2df41ca83450e3a07cc56d8e030dc2020440087e3053e31c41d49861000a453a057c0d51b3e2b6c5ff882101dd01ce38f803500e6000456d407386aa1c7c01a8d211c0a0d1407a8b7c806b02bc38f80730d9204b401a80f7175e1b4c61140f78e3e01cc07b8035015e1b24096871d0daa0b5c07d94af0da622d44598c6d18de21bcb7f822518d503ee38f807301ee00d405786c9025a1c743838bfb173a0e4c116833127ba1cf207bc38306fe2eba07ac39503e603c68998753224902be38f8073025a0d54547800101820a22039c0f101ea1b8405798610e3e03dc1c188811172200c03940f78e3e291a07ac71d0dc202bcc3082e10e3e0e1400680f50ea62feca7c8b9c815f1c7c1bc8035000614e445c880300e603dc5fe8b9d068a2212039ca1f148e01cca7940358dc2618404b86e130c20e3c370986101e20de438f80e50a7222e440188b70f7622cc41b958503120a5438e80fb01ee06ac5fe8bfb126602bc37683452a9206dc1e085830b0200d207dc6e130c203c41bc871f0a7222e440188b3106e561438e870715b22b5c03986ed31d6518cc29872b15862b540898619067e19b406a819d0796123207bc71f110200141c788b70f7603d49b88189000607d407240f5910222e440188b50fba209438f800301ca0f642398c4f18de0354c158b2881e31c7c68f8d21151e1bb4c5188b5116e1f743dd807101e20014077871f07b207d4c108c3281e31c7c16f986118660f64077c00301c903b61c78e69001903ae1c280e78ed2039c00640e9a17a496c93240e7800a45fa01ec2430079037e58283eb1605035e85f917d039249b2069c82b12fd033e36b8e80818f004c9f540a1ab4e4082038cbc700bf2f3c03880b9115a4d9402f8bc480e328fc1c28bce80bf01c45df805f0d0628fc06382ad310a2c2a038cbcf147e017c06380d52ede16ac585872903e62f341c28663116e1eec5e2982302521a4a02fcbc517a2017c5858bcf179a064c51f405f97a22f3c0678bc301a62f042778bcd0dda1c24050883700be2efc9999335171e3c245de88bf293a4ddcc51807080bf13bc5e785ad00ba2f2c3bd88bf26324ddc5de94c500be1e42069cbd1179e527c3848bcc819f2f445e78bc5180e2f32063cbc51786033c0638bbc819f2f3ca1f8bcc818f2f0c5e6889300062ea205cd5b72b1a2f3205ac30d19a502ce002860f03e502c61cb8d1e814f19ac13940a584821da204fc9eb1be1026608982e9016902169a28b1a81070e742fe40818702614a03bc3452b9901b638b901a806b00d405882cc80d300041cd40598d224c4a02bc2df0a090156aa488432a15013e2d280930b45011ec6d86f10e12015c2748be105aa2b2419c83191066605a020c069148900ee926829b207500de69e8d2f152a34ec015d4a910aa)))) (q (q (ReplayFast.packedGroup 6 0x13aca1f873d12162d3c001829280ff2d9c5af807916d252b45b0407996ce1bb45b2406d872e01e202fc5b922f10106023802b1e1900f601e806d00be011c03f802b117e010452a407f80da2922020c39d001500f602f804100e20df41ca803d008e01d4015880310c6614c4d785c10b860d141a1834101e62fc4022c02b10c6170c21a80750f7a1bdcaaa94df00fe22cc26a8813105e23bc3c09615008a06ea03fd55525fa4f6a036c06d00fe01040f985a304e901fe0f980ea808301fc01e805f008e01045fb89cf17b6000c5d986f900e2176404d87910b8e640c6054041808e00f40158863008101d642e88b913d5010603a807f00be170427d808100060102040c03d008e021203ac07f00ea017c01e85c3099e17042b6804700e20204042c539115a4d94026818f1fc90206007954d2e4a4b1434793ef03b619bc001856b0a0e44ba03ac05f0b8201c403a808100062ebc2ba80d8810300f400780470102107429c84e5115a4d94a0e940b17a501d6023807480ff011c38f84ef083a01fc29c88b9100601b41dd850700e101b6036805e81032eac9538bac80ff011c0d3871f09de107427d866f00fe0364376958d116622dc45c88370eee200c2e18081072201042b44081899e1a0c0c6807080ff017c023951d1172200c1478070808303040204059a53201cc1d480590f6a31d4b04407580ea547202fcb1d0dda0214586805f16220204589807f164200f402386830cde01f40488263161e1cf430c845f09ae22cc78a883f09264ee4af5408580fe2c8402380811626273c01e405f81022c4c023809f010a2c3402f8740813f1bdc0408b13008e3c2439d805f916620dc02f8b1c810b19c458e80811626011c38685712b1a22cc41b983b25020212040c0470102199c7848b0d163a01f4376873d116620dc03898eb2ef65a045884081808e01f439f88b3106e2c7404098eb00e102160628b0881032c74023873f1172200c0408b11010a10fc584408580fe2c84041c71f09de1072040c07f16420e44341802480ff044c58a80cd162606b45878047163a1bb4ac6883d116622b4583883724f201c4041977b010a1864aaf4079808e4a2203ad2f9051d01b61ca8070807b01c401e8bb1180a01b458a8c0106761be402398530ffe1ff441b937731d65decb9182e505061864a2185d280db00f40008a4880cf0e3c006403d80e229240338c050dda3004622803d17e9019e5248b15180a0c3c0018bd8808f0dfc1c1838506f2011c03082df018a29245288a412a1e22b49b29427148e01b40078067021d01b6023837f070a01842d28383148229241bc876914aa612cab397d9016d019e0c49306808f101c1c1838506f201045248a51008e000c52a40638022005a02fd82900e1015694a80d8806f2b6401b800100be5f64002807300a9017e01b8c6f00aa381401b80d517fa36743238df0806f017c6378037075201b201bc037117e019c031406b857e01ca02fcb7b00d6039402f88ad1172200c93c83a31c0e000c06c8e05051e347a02fc05f1c0901ae7028b7b1be2063c035885b116e55ca039c00f2a9901b6007954d000a5eb406040679c0a0e1456c4063a6ee4cb404f8e04806f2dec01b8e0680ab00047028055117e4ddc02fd5b917f9015616f8e071c0a320c63797b9031237c41ef80b125fd00deaad8d1e806b0ba40008a9a804b028c012402ba65a4ddc4f54025801e1d9a00bc97f269e0842007c71f001e04240d881f3002e1d6c3a9917e802f00dc0078015070a06c40f9802b006a005c012807322fe06c40f98fc106fa1c7438f874f213615b436f86d50a76458c93f8531022e516435086a91c7d009600687512281005e007871f0dc21b54a8b8279002e058c8e3807300fe0094ac280dd00f100de0078d3504ee00d438f8015003602ac0a581f3068a0e5407896a900c500ae02f802b001e09dc01a8707006e34d40a58345072a542c02a88450d8e0cca01bc0350056003c1be82770e3a1c1c376943f00aa34c4678806d065a019c30c803680db00d4007827700561bb402a889d26ee24b45e34063a13a1d4c848405f801e349402f800f1c21017e015800f04ee0d1438386ed0e5a229c401982b002900ae007871f0211003e01a871d001e018c05680750056044c54b80d5152201b4545402b801e018c056807500be00ac000808106f2000c2d286e2805700d40078063015a01d40158b4a80eb06c40f98074810300d438e80af01aa02041c68d431a5601b468240af96960e3404040ad801e017c01a871f0aea2a646a3838d017222b49b28d290aea643c8178d03031e03545a14081801a1d4491b4075a2e61d448bb40638e3e0b04007806300ea020407a986500122a6a040c06300ea003c38f80812a1200d4b87917f0eb600ac49f84bd0cde3c0a040c71f0b6a5c3c8bf407580c6003c02f871f0b1615b401a871d0e0e035403a80811a4e34a467e869906460c4430c803719dd020633480811a06340434c943f0c32186c6748037a88600da040c4eb00da5adc3768d4080eb350c6958d0509d61c64253884113d233da031c00f00be1d44031856d299e2202015c11300562d22031c56d020100f6c8f9886801f00d401e8575001e1c7c03185a524ca169461f82c127ea0d148964063806a00f42ba800f0e3e01d4031811301de162ca848093296d) (q (ReplayFast.packedGroup 6 0x44026976f07221c7c00d805900d6008c0238075008a50d440183bd083a00f427782c9186101c6011804d0022006c69486ed286a00f432b8c34809b0164011804700e201cc04288b70eee0134a548d18809b021445b8777115a4d9400d804d2952063c54740739a5200dc4e78cf480e3000c035405980d6008c02382770dda01641be808300d7008c00b8355008e019e0f982ea80b3000c03340238022006c6a38d351a56008c9c180588047004469a8d2b1a8e01ac64f807106f601cc2d58d210476008c67b82c908be140461e407380e2005c1aa912f00e6654c61e82c9239901ae69a80111a56351c021806b00ee1d4c20e800309de33dca618d2080ef02bc008406b803634ac6a385ab00b334842ba84eb288e2a6a021c37d0036351c6958d1513be063c54d401980120122008c06b0032010c1c88047007a005cc3f80108087006403580770036011c00183a9007a55ac6178f1f185900660358019008e006c0078003083a15a42d285b50a12010c27b81f32b36033a00cc05900d6006400d803d0cae03a202cc059071e027202cc05900d601dc01e8669008e0b3c4f3405980d6005c023803d125a22e440183c1058a0e3c02c407780d6006c13b8cff1a4a00f449688ad26ca0ab400a406b9a0a003c00d868300d61d8405c8071187a0b2406580071cca654c808406b8036003c0358d471a5601c403b87b9193e1f84001841d265a33dc272941c80d730f40358a9a80ef006c0658399052a0ba41a5807700f25fe4aed80e3200901e6050912480ef006c06582951bca01dc81195a7225d01debfc95db08e9019e6788d1b2a5a3492032c71d0115016e01e8a52809307cc012c4bf0092000c01240498ed245fa012c355002e44ba00ec0db00cd006e00e801b0ed23284089401b803a012406c801b008e005c59a802516460e4c1dd92f90109012604c800f0092007400d811301ba0e4414b4049803a0d5471280490e861da418540499692006c5cb8025165e0e4c02440258d060ea40124049808e5644a8e401d80fa012400d8047022607cc98d917d0122220445688b711724d943bb87bb1006007402f805b03120da40fa847f16a64c945ad401d8226006c02481f32636024444088b91006011c007806b003a00142b4839124ee0eec1a28b2480b7004c0f982df018a017c342805b00ca193432d82cb308a2aec1c8830d07ba0ef2032c0c5002607cc02f805b0d0a01947bf84c915761acc05a40658b6e0d342e184cf31d1016e22f97b509ae63a402ac34d0b6d012602480550036011c08981f301cd015616f80fe809316940f980030ed20fa200ec01b008e000c0078b57083a55c427288ad00f62e0200dc01b16ea2d2c02488c1106e01fc03e401b80362e445a5801d00aa2cf402d811280ab026c1cb8387172601dc5ca401d9696015402488bf265a00745be85b717060194c87807880cb1da438240559696044c02a8b3d00b70194787809a80ab006c5c88b4b00aa026c1cb8b95068a57345c98b83070e13ac5be405596b22d2c04d839712c22e0a00dcb4b172a0d143368049118220dc00d8b3d003a026c38a807d0ed227845ba80a3018a488cb85835b2bae58ac09e90c128660e24840404988e2026a00dcb1f01360e5c38a833b3142016c598804904524f243f7801a809309ec19d866d01360e5c5ca80550ffe23041dc9345058a2e4cc6e80493049015616b866d01361c5439a88372fa25e2436a87010c322dd49e180812d25006e04d8397315d005e02a81b1012617bc00b801a81275f04be48069194a0e6c11785ee80331bb400c405580d2329200dcca5001e0e6c0f980c101ba0d741b1994680331be406c4017808e5f02008c92d00a9002e00c8a1f001600fc6478c810dda011cc5188b910062e9c33480170022133c4f340178032011c1c884950775004650f8019001600fc64786ed314622dc3dd88ad26ca011c04a80050ed22e9c63d8011308a06240fa8521189611fc62b40118c9e195435d80ab14b20da40f4400b80160e443a18a1f00020b7c3b4801b00220dbc010897f0206005a00dca1f00161d0c1c887690032006c3768709000a0d64a958189308a19543278a1f24da169441a8f6f079e45fa00dc3971875002e00d8ba3003222044569279001631da00dc019003601b4038401b803224b411b88ac80332e9400c8a1f0702006c01fc64b0159006e50f8c8d18e2006c2ba8769012a0014934963522fd006600c8c450ed230f46468345192231e45f0847118c623041c388371912518c642866d007e16941b28092807f0b7c062922124da573caee970b068e00fca7840e9801e287c06ec0c10ad1036e2878e68819b041c2d9405d8b5a0172022c6f7008e1cf445b87770b8215f42e188b910060ef41dd825701e6011205cc00f253902c6027948a80a3014428040af801e5c92056c00f269902ae00b80f912fd029600783ab234d027e1cb88c1118e1fbc40189f3077208a4162937e813700745cc4091807a2c7a042c0472b1902062e38b9280ff63ac5ca401d8146007400185a5249d007608981f3172a2d2c1a2800f0ad22e0c39b807d0d062cf41aa8065017a139c896836306c22df42d2838b003a40c203ccb3f00f22d9c023873d1172200c5b2807f068a028c1dd8391072e02948ce8b6880ff2d7c03c8b67008e01fc5b2870d16c2) (ReplayFast.packedGroup 5 0x417e80c5000a07940a396e52d72035c0548768801f192c007817b0066005462287691d06025200ac001018a0bf4266876924d9003e325801300020054181803f0ed2003a00ac17b25e638c4015803f002900ae2c7897a802b228c7f081a521d5002e4da800a802300ec005400f82f64bcc75c81cf24d900360068b010022003c00a85b900910056008801b001a003c582801507422a6a00ac011001a003c5828ae7002a062402485b7009e5604461802b00220124c2295d1309500ae4378685001a003c5828a5304e2196c13d8a1f0cfa00ac57b85c50cca1bbc4d68aaf3002135c061808c805709ec50f82810022012400d800d14a662dc57e80a7155e600448396692f0a156c9f54015801a003c582870900222b9c19b88c710062a6c006800f160a0d1400a8a1f04f611fc49d8aae802b004400d800d14a60b24bee4011801a2b9c006800f14a6004450f82c90ed2001c52c80208023003400882df2f720e9c0c48a9b2f5a0de413d800d001e2c141cb847112761ce4557885b0a0211442ce86d10216027a008c38f001a294c3608061001e2c14580806915360d54834839723f60e9c50f400f801a294c00a8ae70e6e003c03086c1071e00e40088c4515b62c04275891900690046007838f001a294c360806103e6004419d80bc801f013c006802b15b6003c20e8037003607cc008814b1282426201bc02b000600345578adb15ce005406a8b0105b22b02015cc45001a013c0158ac10b56493a015c01b018a0034573804f002a0b7c00180a903e62abc5668043072a13448a684a90089003601e8041001a1d0c3b4801d00563ebc01b8a470dda24b44569279077e2b4450f82b72a550106006804700de0102015c00d00560106548806d15c900ae015800d007a1d0c02380411e220e5c05b81d71516537c2d698a9151100ae277800d007a011c020802b1e220e5c45f8a8b0ef6017454b403d801a085402d800d0b7e0cda006c04f00b200f4006804d03e60b7c062805f22f201544834059801a01342d28c98809b07cc00d8011009e016c1ca956b229a01161d48a1e801b00f40068003153a19bc00a80c5008e1da406f8b0315ba2954376958d0e1e0d1445986d3060220dc50f856d31b65dec2468acf0c3202c423b901c801b005401e8047001a1da462280d5001e107429c81d909ca22b49b2804501ca2a9469c8a9e808b50745688ab706462b92006c0a5001a1bb4581400d814a00f452a8881115a4d944598837153a011c00680a515622ba4027942715ba2c0c00a80c531d655241a28acf0ada64ac18194f0807b011c1c7804f06aa0e6c8ff40239b1e274435e401180e2))) (q (ReplayFast.packedGroup 4 0xe3cc2282df00320014b3495ab01fa5e1400e802d017611ac337847f2d3600d40148027039e1a041228dc700361da4754849102b262c4b1481f9140e021c7428007182a2fcc0b289a0803762c43b4886a800b005400c800f000a1da47b740098012009200ac0132a4e004c007800106e6005400d81a3003b03f44a2802c80370004007801a802b00040078015003707cc5ae401580260dd4173965d000201241b987570cb2014406d8945003659a4ad5802d2d4a2dca009c01d003e00540078013007e1da47564015805609ec140801d002a00bc01940359b1e0b4a019c013000a07e452c803f0b4a05d43b493e701c100be00e8103020a25fc009803f0ed100ae00e81f3002a548c000401f81fa52ea00ec015001e00745ae80092cd207a4024401d8caa0a0400e80bf0a7e025c3b480d2803b003c0048f46802b005400cc03f002500560078769003a0d8402b81a2801f003c024800903e6003e0078769003200548bf400f8002012c00740198002003c0bd96e9062638c49798153003216942d1866f00a6144c292802f004e0a3478984a10f0a007c31a96110ed21c8403240199666003a00ac009002a19bcb6e81cf001e000471885a3060a014a00ac5a5001f003cb6e8650802707cc00c400f801e54a400d81f3018d003e0078e5b0026) (q (ReplayFast.packedGroup 3 0xc6c34382c3256e5a4496e400b8022003c0098007000a02240f983131116002a009c00f0022001c04782df004653aa007c1052c7604140088007000a0054358869f0d56120404481f3062629640008013001e033482180c50bea03244e982c2802b00440038005011207cc189819100170004068800a8027040c00380050002066c0df82df124e00d418d8d8f06d20b0c1008030802300140f981c3015a1da2003c0b3000a05ecb3281f3015a004c9798769032200440034013816607cc05687690026193432983ce8027001408b817b028214942d2866f1d31003ebec806304f900263b48020800b0054009800f0012) (ReplayFast.packedGroup 1 0x6800301b6000c0008355002e019a001c0050012000c2d28650800b001470a8005000e004400780130016040c04481f30626000482182d305be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37835 : (runProg 6 (evenMask 217) (s37835,get4 s37835 0) p37835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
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
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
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
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h86 h91 h93 h96 h109 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s37835 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R Z6935 u16 16),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4701 u126 126),(R Z7694 u47 47),(R u65 Z840 65)⟩,⟨Z1765,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1765,Z1765⟩,⟨Z2645,(R Z5804 u124 124),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z169 68),Z3797,(R (R Z7171 u47 47) u64 64),(R u68 Z169 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R Z4794 u78 78),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z1959,(R Z5297 u112 112),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6106,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4058,(R Z7412 u16 16),(R u68 Z373 68)⟩,⟨Z1325,(R (R (R Z4901 u78 78) u124 124) u126 126),Z1325,Z1325⟩,⟨Z2145,(R Z5459 u91 91),Z2145,Z2145⟩,⟨(R u121 Z2980 121),Z6402,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4310,(R (R Z7488 u16 16) u64 64),(R u68 Z589 68)⟩,⟨(R u32 Z1514 32),(R (R Z5033 u109 109) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2259,Z5701,Z2259,Z2259⟩,⟨Z3353,(R Z6658 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,Z6983,(R u65 Z25 65)⟩,⟨(R Z913 u86 86),(R Z4735 u78 78),(R (R Z7729 u46 46) u64 64),(R Z913 u86 86)⟩,⟨Z1816,(R (R Z5192 u86 86) u126 126),Z1816,Z1816⟩,⟨Z2680,(R (R Z5837 u109 109) u126 126),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z213 65),Z3861,(R Z7226 u64 64),(R u65 Z213 65)⟩,⟨Z1153,(R Z4839 u78 78),Z1153,Z1153⟩,⟨Z1976,(R Z5326 u91 91),Z1976,Z1976⟩,⟨(R u120 Z2896 120),Z6186,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4118,(R (R Z7433 u16 16) u64 64),(R u65 Z428 65)⟩,⟨Z1344,(R Z4920 u86 86),Z1344,Z1344⟩,⟨Z2178,(R (R Z5479 u91 91) u126 126),Z2178,Z2178⟩,⟨(R u121 Z3039 121),Z6462,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z657,(R Z4486 u112 112),Z7576,Z657⟩,⟨Z1572,(R Z5067 u86 86),Z1572,Z1572⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z5724,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3415,(R Z6733 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,(R Z7038 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4756 u78 78) u86 86),(R Z7768 u64 64),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),Z5248,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z5962,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3883,(R (R Z7291 u47 47) u64 64),(R (R Z280 u78 78) u86 86)⟩,⟨Z1180,(R (R Z4857 u78 78) u126 126),Z1180,Z1180⟩,⟨Z2021,(R Z5382 u109 109),Z2021,Z2021⟩,⟨(R u57 Z2914 57),Z6253,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4186 u86 86),(R (R Z7450 u16 16) u47 47),(R Z488 u78 78)⟩,⟨(R u32 Z1399 32),(R Z4956 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2215 u47 47),(R (R Z5500 u91 91) u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6518 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z734,Z4586,(R Z7624 u47 47),Z734⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5092 u86 86) u91 91),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z5753 u109 109),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3489,Z6798,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3758,(R Z7114 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z4775 u78 78),(R (R Z7837 u46 46) u47 47),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5274 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z6030,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,(R Z4016 u78 78),(R Z7361 u64 64),Z330⟩,⟨(R u121 Z1270 121),(R (R Z4877 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2072 120),Z5411,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2938 121),(R (R Z6338 u16 16) u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4252,(R (R Z7470 u16 16) u46 46),(R Z544 u91 91)⟩,⟨(R u93 Z1475 93),(R Z5004 u109 109),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2236,(R Z5670 u126 126),Z2236,Z2236⟩,⟨(R Z3259 u125 125),Z6561,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z751,(R (R Z4642 u109 109) u126 126),Z7650,Z751⟩,⟨Z1729,(R Z5138 u86 86),Z1729,Z1729⟩,⟨Z2599,(R Z5777 u126 126),Z2599,Z2599⟩,⟨Z3538,(R (R Z6878 u46 46) u47 47),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z6940 u16 16),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4706,(R Z7704 u64 64),(R u65 Z851 65)⟩,⟨Z1788,(R (R Z5172 u86 86) u112 112),Z1788,Z1788⟩,⟨Z2649,(R Z5816 u126 126),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z173 68),Z3803,(R Z7189 u16 16),(R u68 Z173 68)⟩,⟨Z1090,(R (R Z4801 u78 78) u91 91),Z1090,Z1090⟩,⟨Z1964,(R Z5305 u126 126),Z1964,Z1964⟩,⟨(R u117 Z2843 117),Z6129,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,Z4080,(R (R Z7420 u16 16) u47 47),Z387⟩,⟨Z1329,(R Z4905 u86 86),Z1329,Z1329⟩,⟨(R Z2161 u46 46),(R Z5464 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),Z6414,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,(R (R Z4338 u91 91) u109 109),(R Z7511 u64 64),Z599⟩,⟨Z1518,(R (R Z5039 u112 112) u124 124),Z1518,Z1518⟩,⟨Z2267,Z5708,Z2267,Z2267⟩,⟨Z3372,(R Z6678 u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7000 u64 64),(R u65 Z30 65)⟩,⟨Z917,(R Z4741 u78 78),(R Z7740 u64 64),Z917⟩,⟨(R u4 Z1825 4),(R Z5206 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u56 56),(R (R (R Z5850 u112 112) u124 124) u126 126),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z225,Z3866,(R Z7247 u64 64),Z225⟩,⟨Z1160,(R Z4843 u78 78),Z1160,Z1160⟩,⟨(R Z2001 u47 47),(R Z5361 u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2900 120),Z6206,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z440,(R (R Z4130 u86 86) u91 91),(R Z7438 u16 16),Z440⟩,⟨Z1352,Z4928,Z1352,Z1352⟩,⟨Z2182,(R (R (R Z5485 u91 91) u109 109) u124 124),Z2182,Z2182⟩,⟨(R Z3073 u64 64),(R Z6478 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4522 u109 109),Z7583,(R (R Z675 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R (R Z5073 u86 86) u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R Z5731 u109 109),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3422,(R Z6781 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R Z7070 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z7790 u64 64),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z5256 u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z5978,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z291,(R Z3963 u124 124),(R Z7302 u16 16),Z291⟩,⟨(R u32 Z1184 32),(R Z4862 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2027,Z5389,Z2027,Z2027⟩,⟨(R u57 Z2920 57),(R Z6294 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z500,Z4206,(R Z7454 u16 16),Z500⟩,⟨(R u32 Z1406 32),(R (R Z4963 u91 91) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2221,(R (R Z5507 u91 91) u124 124),Z2221,Z2221⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6530 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z738,Z4602,Z7633,Z738⟩,⟨(R u65 Z1689 65),(R (R Z5096 u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5758 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3496,(R Z6828 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R Z7124 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z4779 u78 78),(R (R Z7847 u47 47) u64 64),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R Z5278 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2762 53),Z6050,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4026 u78 78),(R Z7388 u46 46),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z4882 u78 78) u109 109),Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R Z5443 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6354,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4274,(R (R Z7475 u16 16) u46 46),(R u4 Z554 4)⟩,⟨(R u93 Z1481 93),Z5011,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2240,(R Z5677 u124 124),Z2240,Z2240⟩,⟨(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R Z6586 u46 46),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z755,(R Z4654 u112 112),(R Z7659 u64 64),Z755⟩,⟨Z1738,(R Z5148 u86 86),Z1738,Z1738⟩,⟨Z2605,(R (R Z5786 u124 124) u126 126),Z2605,Z2605⟩,⟨Z3566,(R Z6897 u46 46),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R (R Z6945 u16 16) u64 64),(R u1 Z16 1)⟩,⟨Z879,(R (R Z4722 u124 124) u126 126),(R Z7714 u46 46),Z879⟩,⟨Z1796,(R (R Z5177 u86 86) u112 112),Z1796,Z1796⟩,⟨Z2661,(R (R (R Z5821 u109 109) u112 112) u126 126),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z180 1),Z3833,(R Z7193 u16 16),(R u1 Z180 1)⟩,⟨Z1100,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1100,Z1100⟩,⟨Z1968,(R Z5312 u126 126),Z1968,Z1968⟩,⟨(R u117 Z2847 117),(R Z6154 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4092 u109 109),(R Z7424 u16 16),(R u1 Z398 1)⟩,⟨Z1333,(R Z4911 u86 86),Z1333,Z1333⟩,⟨Z2167,(R Z5468 u91 91),Z2167,Z2167⟩,⟨(R u57 Z3010 57),Z6430,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z606,(R (R Z4362 u91 91) u126 126),(R Z7527 u46 46),Z606⟩,⟨Z1553,(R Z5045 u126 126),Z1553,Z1553⟩,⟨(R Z2292 u124 124),(R Z5714 u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3380,(R Z6694 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R Z7021 u64 64),(R u65 Z34 65)⟩,⟨Z940,(R Z4745 u78 78),(R Z7753 u64 64),Z940⟩,⟨(R u4 Z1833 4),(R Z5212 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2704 120),(R (R Z5860 u124 124) u126 126),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z248,Z3875,(R Z7256 u64 64),Z248⟩,⟨Z1166,(R Z4848 u78 78),Z1166,Z1166⟩,⟨Z2007,(R Z5370 u124 124),Z2007,Z2007⟩,⟨(R u120 Z2904 120),(R Z6222 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z459,(R Z4154 u86 86),(R Z7442 u16 16),Z459⟩,⟨Z1363,(R Z4935 u126 126),Z1363,Z1363⟩,⟨Z2186,(R (R Z5489 u91 91) u112 112),Z2186,Z2186⟩,⟨(R Z3078 u64 64),Z6493,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z705,(R Z4546 u126 126),(R Z7594 u47 47),Z705⟩,⟨(R u32 Z1607 32),(R (R Z5080 u86 86) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2447,(R (R Z5736 u112 112) u126 126),Z2447,Z2447⟩,⟨Z3428,(R Z6786 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R Z7075 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4765 u78 78) u86 86) u124 124),(R Z7802 u64 64),(R u4 Z982 4)⟩,⟨Z1871,(R Z5261 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z5994,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z304,(R (R Z3978 u78 78) u86 86),Z7333,Z304⟩,⟨(R u120 Z1218 120),(R (R Z4868 u78 78) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2032,(R Z5396 u109 109),Z2032,Z2032⟩,⟨(R u57 Z2928 57),(R Z6309 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,(R Z4222 u109 109),(R (R Z7460 u16 16) u64 64),Z517⟩,⟨Z1418,Z4992,Z1418,Z1418⟩,⟨Z2225,(R Z5656 u112 112),Z2225,Z2225⟩,⟨Z3243,Z6542,Z3243,Z3243⟩⟩,⟨⟨Z743,(R Z4611 u124 124),(R Z7642 u64 64),Z743⟩,⟨(R u65 Z1700 65),(R (R Z5101 u86 86) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5762 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,(R Z6838 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R Z7134 u47 47),(R u68 Z161 68)⟩,⟨Z1023,(R (R Z4784 u78 78) u91 91),(R (R Z7852 u47 47) u64 64),Z1023⟩,⟨(R Z1945 u46 46),(R Z5283 u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2785 117),Z6066,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4032 u78 78),(R Z7399 u16 16),(R u4 Z347 4)⟩,⟨Z1305,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1305,Z1305⟩,⟨(R u121 Z2117 121),(R (R Z5447 u91 91) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2949 57),Z6366,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4291,(R (R Z7479 u16 16) u46 46),(R u4 Z566 4)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5015,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2245,(R (R Z5684 u109 109) u124 124),Z2245,Z2245⟩,⟨Z3325,(R Z6614 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4668 u112 112) u126 126),(R Z7681 u64 64),(R (R Z806 u78 78) u112 112)⟩,⟨Z1749,(R (R Z5154 u86 86) u124 124),Z1749,Z1749⟩,⟨Z2609,(R (R Z5793 u109 109) u124 124),Z2609,Z2609⟩,⟨Z3577,Z6907,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z6972,(R u65 Z21 65)⟩,⟨Z888,(R Z4730 u126 126),(R Z7724 u47 47),Z888⟩,⟨Z1808,(R (R Z5185 u86 86) u126 126),Z1808,Z1808⟩,⟨Z2666,(R (R Z5830 u109 109) u126 126),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3854,(R (R Z7198 u16 16) u46 46),(R u65 Z206 65)⟩,⟨Z1135,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1135,Z1135⟩,⟨Z1972,(R (R Z5319 u91 91) u109 109),Z1972,Z1972⟩,⟨(R u120 Z2892 120),Z6170,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4110 u124 124),(R Z7428 u16 16),(R u65 Z421 65)⟩,⟨Z1337,(R Z4915 u86 86),Z1337,Z1337⟩,⟨Z2174,(R (R Z5473 u91 91) u109 109),Z2174,Z2174⟩,⟨(R u57 Z3014 57),Z6450,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z624 u29 29),(R Z4367 u91 91),(R Z7566 u64 64),(R Z624 u29 29)⟩,⟨(R u32 Z1561 32),(R Z5056 u126 126),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5719,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3386,(R Z6710 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R (R Z7031 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,(R Z4750 u78 78),(R Z7762 u64 64),Z947⟩,⟨(R u4 Z1838 4),(R Z5216 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z5868 u126 126),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z258,Z3879,(R Z7282 u64 64),Z258⟩,⟨Z1176,(R (R Z4852 u78 78) u112 112),Z1176,Z1176⟩,⟨Z2012,(R Z5375 u112 112),Z2012,Z2012⟩,⟨(R u120 Z2908 120),Z6238,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z469,(R Z4169 u86 86),(R Z7446 u16 16),Z469⟩,⟨Z1394,(R Z4945 u112 112),Z1394,Z1394⟩,⟨Z2193,(R Z5494 u91 91),Z2193,Z2193⟩,⟨(R (R Z3179 u46 46) u64 64),Z6506,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z722,Z4570,(R Z7602 u47 47),Z722⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5086 u86 86) u126 126),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2451 u109 109) u112 112),Z5746,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3451,(R (R Z6790 u16 16) u47 47),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3738,(R (R Z7079 u16 16) u47 47),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),(R (R Z4769 u78 78) u91 91),(R Z7826 u64 64),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z5268,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z6014 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z322,(R Z3988 u78 78),(R Z7349 u46 46),Z322⟩,⟨(R u57 Z1244 57),(R (R Z4873 u78 78) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2060,(R Z5405 u124 124),Z2060,Z2060⟩,⟨(R u121 Z2933 121),(R Z6322 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z526,(R Z4242 u124 124),(R (R Z7464 u16 16) u46 46),Z526⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5000 u126 126),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2232,(R Z5665 u112 112),Z2232,Z2232⟩,⟨Z3254,(R Z6553 u46 46),Z3254,Z3254⟩⟩,⟨⟨Z747,(R (R Z4622 u109 109) u112 112),Z7646,Z747⟩,⟨Z1717,(R (R Z5130 u86 86) u109 109),Z1717,Z1717⟩,⟨Z2581,(R Z5768 u112 112),Z2581,Z2581⟩,⟨Z3527,(R Z6847 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3792,(R Z7151 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R Z4790 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1952,(R (R Z5290 u109 109) u126 126),Z1952,Z1952⟩,⟨(R u53 Z2819 53),(R Z6090 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4048 u78 78),(R Z7403 u16 16),(R u68 Z366 68)⟩,⟨Z1316,(R Z4893 u78 78),Z1316,Z1316⟩,⟨(R Z2131 u109 109),(R Z5453 u91 91),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2953 57),(R Z6386 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4304 u124 124),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u68 Z581 68)⟩,⟨Z1500,(R Z5022 u112 112),Z1500,Z1500⟩,⟨Z2253,(R (R Z5691 u112 112) u126 126),Z2253,Z2253⟩,⟨Z3339,(R Z6638 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4686 u126 126),(R Z7687 u64 64),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1761,(R Z5159 u86 86),Z1761,Z1761⟩,⟨Z2623,(R (R Z5799 u112 112) u124 124),Z2623,Z2623⟩,⟨Z3613,(R Z6917 u16 16),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z6936 u16 16),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4702 u126 126),(R Z7696 u64 64),(R u65 Z843 65)⟩,⟨Z1770,(R (R Z5166 u86 86) u109 109),Z1770,Z1770⟩,⟨Z2646,(R Z5809 u126 126),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z170 68),Z3799,(R Z7173 u16 16),(R u68 Z170 68)⟩,⟨Z1082,(R (R Z4796 u78 78) u124 124),Z1082,Z1082⟩,⟨Z1961,(R Z5300 u124 124),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6110 u16 16),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4064 u91 91),(R Z7414 u16 16),(R u68 Z377 68)⟩,⟨Z1326,(R (R Z4902 u78 78) u124 124),Z1326,Z1326⟩,⟨Z2151,(R (R Z5461 u91 91) u124 124),Z2151,Z2151⟩,⟨(R u121 Z2981 121),Z6406,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4322 u91 91),Z7490,(R u68 Z590 68)⟩,⟨(R u32 Z1515 32),(R (R Z5034 u109 109) u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2261,(R (R Z5705 u124 124) u126 126),Z2261,Z2261⟩,⟨Z3355,(R Z6662 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R Z6989 u47 47),(R u65 Z27 65)⟩,⟨Z914,(R (R Z4736 u78 78) u91 91),(R (R Z7731 u47 47) u64 64),Z914⟩,⟨Z1817,Z5199,Z1817,Z1817⟩,⟨Z2681,(R (R Z5841 u112 112) u126 126),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z214 65),Z3862,Z7228,(R u65 Z214 65)⟩,⟨Z1156,(R Z4840 u78 78),Z1156,Z1156⟩,⟨Z1977,(R Z5355 u109 109),Z1977,Z1977⟩,⟨(R u120 Z2897 120),Z6190,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4120,(R Z7434 u16 16),(R u65 Z430 65)⟩,⟨Z1346,Z4921,Z1346,Z1346⟩,⟨Z2179,(R Z5480 u91 91),Z2179,Z2179⟩,⟨(R (R Z3050 u91 91) u124 124),Z6466,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z658,Z4490,(R Z7577 u64 64),Z658⟩,⟨Z1573,(R (R Z5070 u86 86) u124 124),Z1573,Z1573⟩,⟨(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126),(R (R Z5725 u109 109) u112 112),(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3417,Z6734,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,(R Z7053 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z4757 u78 78) u86 86),(R Z7779 u47 47),(R Z968 u91 91)⟩,⟨(R u68 Z1857 68),Z5249,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z5966,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3884,(R Z7296 u16 16),Z281⟩,⟨Z1181,(R Z4859 u78 78),Z1181,Z1181⟩,⟨Z2023,(R Z5383 u112 112),Z2023,Z2023⟩,⟨(R u57 Z2916 57),Z6258,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4190,(R Z7451 u16 16),(R Z491 u78 78)⟩,⟨(R u32 Z1400 32),(R Z4957 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2216,(R (R Z5501 u91 91) u126 126),Z2216,Z2216⟩,⟨Z3211,(R Z6519 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z735,(R Z4590 u109 109),(R (R Z7627 u46 46) u47 47),Z735⟩,⟨Z1659,(R (R Z5093 u86 86) u91 91),Z1659,Z1659⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z5754 u112 112),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3491,(R Z6805 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3759,(R Z7117 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z4776 u78 78) u109 109),(R (R Z7841 u47 47) u64 64),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R Z5275 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6034,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z332,(R (R Z4018 u78 78) u109 109),(R Z7366 u46 46),Z332⟩,⟨(R u121 Z1271 121),(R (R Z4878 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2078 u112 112),(R (R Z5415 u124 124) u126 126),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2942 121),(R Z6342 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4254 u91 91),(R (R Z7471 u16 16) u47 47),(R Z545 u91 91)⟩,⟨(R u93 Z1476 93),(R Z5005 u112 112),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2237,Z5671,Z2237,Z2237⟩,⟨(R Z3260 u125 125),(R Z6565 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z752,(R (R Z4644 u109 109) u126 126),(R Z7651 u64 64),Z752⟩,⟨Z1734,(R Z5139 u86 86),Z1734,Z1734⟩,⟨Z2600,Z5778,Z2600,Z2600⟩,⟨Z3540,(R (R Z6880 u46 46) u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R Z6941 u16 16),(R u1 Z13 1)⟩,⟨Z859,Z4707,(R Z7708 u46 46),Z859⟩,⟨Z1789,(R (R Z5173 u86 86) u112 112),Z1789,Z1789⟩,⟨Z2658,(R (R Z5817 u109 109) u112 112),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z174 68),Z3806,(R Z7190 u16 16),(R u68 Z174 68)⟩,⟨Z1093,(R (R Z4802 u78 78) u91 91),Z1093,Z1093⟩,⟨Z1965,Z5306,Z1965,Z1965⟩,⟨(R u117 Z2844 117),Z6134,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4082,(R Z7421 u16 16),(R u1 Z389 1)⟩,⟨Z1330,(R (R Z4906 u86 86) u91 91),Z1330,Z1330⟩,⟨Z2163,(R (R Z5465 u91 91) u109 109),Z2163,Z2163⟩,⟨(R u57 Z3001 57),Z6418,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z600,(R (R Z4342 u91 91) u112 112),Z7514,Z600⟩,⟨Z1519,(R (R Z5040 u112 112) u126 126),Z1519,Z1519⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5709 u109 109),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3373,Z6682,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R Z7005 u46 46),(R u65 Z31 65)⟩,⟨Z922,(R Z4742 u78 78),Z7746,Z922⟩,⟨(R u4 Z1827 4),Z5207,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u56 56),(R (R Z5851 u112 112) u124 124),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z228,Z3868,Z7248,Z228⟩,⟨Z1161,(R Z4844 u78 78),Z1161,Z1161⟩,⟨(R Z2003 u47 47),Z5362,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2901 120),Z6210,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z446,(R Z4142 u86 86),(R Z7439 u16 16),Z446⟩,⟨Z1353,(R Z4929 u109 109),Z1353,Z1353⟩,⟨Z2183,(R (R (R Z5486 u91 91) u109 109) u126 126),Z2183,Z2183⟩,⟨(R Z3074 u64 64),(R Z6482 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4526 u112 112),Z7586,(R (R Z676 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),(R Z5076 u86 86),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2444,(R Z5732 u112 112),Z2444,Z2444⟩,⟨Z3424,(R Z6782 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R Z7071 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4761 u78 78) u86 86) u112 112),(R (R Z7791 u46 46) u47 47),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5257,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z5982,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z301,(R Z3973 u78 78),(R (R Z7303 u16 16) u46 46),Z301⟩,⟨(R u32 Z1196 32),(R (R Z4865 u78 78) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2028,(R (R Z5390 u109 109) u112 112),Z2028,Z2028⟩,⟨(R u57 Z2921 57),(R Z6298 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z512,Z4210,(R Z7456 u16 16),Z512⟩,⟨(R u32 Z1407 32),(R (R Z4964 u91 91) u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2222,(R (R Z5508 u91 91) u126 126),Z2222,Z2222⟩,⟨(R (R Z3235 u47 47) u64 64),Z6533,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z739,Z4604,Z7635,Z739⟩,⟨(R u65 Z1692 65),(R (R Z5097 u86 86) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5759 u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,Z6829,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R Z7127 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R Z4781 u78 78) u124 124),(R (R Z7849 u46 46) u47 47),(R u68 Z1013 68)⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6054,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4027 u78 78),(R (R Z7392 u46 46) u47 47),(R u4 Z340 4)⟩,⟨Z1299,(R (R Z4883 u78 78) u112 112),Z1299,Z1299⟩,⟨(R u57 Z2095 57),(R Z5444 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),Z4278,(R (R Z7476 u16 16) u47 47),(R u4 Z555 4)⟩,⟨(R u93 Z1484 93),Z5012,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,(R Z5678 u126 126),Z2241,Z2241⟩,⟨Z3317,Z6594,Z3317,Z3317⟩⟩,⟨⟨Z756,(R (R Z4662 u112 112) u124 124),(R Z7666 u64 64),Z756⟩,⟨Z1743,(R (R Z5149 u86 86) u109 109),Z1743,Z1743⟩,⟨Z2606,(R Z5787 u124 124),Z2606,Z2606⟩,⟨Z3570,(R Z6900 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z6958 u64 64),(R u1 Z17 1)⟩,⟨Z882,(R (R Z4723 u124 124) u126 126),(R Z7717 u64 64),Z882⟩,⟨Z1799,(R (R Z5180 u86 86) u124 124),Z1799,Z1799⟩,⟨Z2662,(R (R Z5822 u109 109) u112 112),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z181 1),Z3835,(R Z7195 u16 16),(R u1 Z181 1)⟩,⟨Z1101,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1101,Z1101⟩,⟨Z1969,(R Z5316 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2848 117),(R Z6158 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4098,(R Z7425 u16 16),(R u1 Z404 1)⟩,⟨Z1334,(R Z4912 u86 86),Z1334,Z1334⟩,⟨Z2169,(R (R Z5470 u91 91) u124 124),Z2169,Z2169⟩,⟨(R u57 Z3011 57),(R Z6438 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z612,(R (R Z4364 u91 91) u126 126),(R Z7530 u64 64),Z612⟩,⟨(R u32 Z1558 32),(R Z5049 u126 126),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5715 u126 126),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3382,(R (R Z6697 u46 46) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7026 u64 64),Z35⟩,⟨Z941,(R Z4746 u78 78),(R Z7758 u64 64),Z941⟩,⟨(R u4 Z1834 4),(R Z5213 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2705 120),(R Z5861 u124 124),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z249,Z3876,(R Z7261 u46 46),Z249⟩,⟨Z1167,(R Z4849 u78 78),Z1167,Z1167⟩,⟨Z2008,(R Z5371 u126 126),Z2008,Z2008⟩,⟨(R u120 Z2905 120),Z6226,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z461,(R Z4155 u86 86),(R (R Z7443 u16 16) u64 64),Z461⟩,⟨Z1364,Z4936,Z1364,Z1364⟩,⟨Z2187,(R (R (R Z5491 u91 91) u112 112) u124 124),Z2187,Z2187⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6494,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z716,(R Z4562 u112 112),Z7595,Z716⟩,⟨(R u32 Z1608 32),(R (R Z5081 u86 86) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z5737 u112 112),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3430,(R Z6787 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R Z7076 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4766 u78 78) u86 86) u126 126),(R Z7811 u64 64),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),(R Z5265 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z6002,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z306,(R (R Z3980 u78 78) u86 86),(R Z7339 u46 46),Z306⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z4869 u78 78) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2052,(R (R Z5400 u112 112) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R Z6310 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z518,(R Z4225 u112 112),(R Z7461 u16 16),Z518⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4994 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2226,(R Z5661 u126 126),Z2226,Z2226⟩,⟨Z3244,Z6545,Z3244,Z3244⟩⟩,⟨⟨Z744,(R Z4614 u126 126),Z7643,Z744⟩,⟨(R u65 Z1703 65),(R Z5127 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5765 u109 109) u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,Z6839,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R Z7136 u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z4787 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),Z5284,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z6074,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4038 u78 78) u124 124),(R Z7400 u16 16),(R u4 Z353 4)⟩,⟨Z1310,(R (R Z4888 u78 78) u112 112),Z1310,Z1310⟩,⟨(R u121 Z2119 121),(R Z5448 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2950 57),Z6374,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4294,(R (R Z7480 u16 16) u47 47),(R u68 Z574 68)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5018 u124 124),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2247,(R (R Z5685 u109 109) u126 126),Z2247,Z2247⟩,⟨Z3327,(R Z6618 u47 47),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4674,(R (R Z7682 u46 46) u47 47),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1750,(R Z5156 u86 86),Z1750,Z1750⟩,⟨Z2610,(R Z5795 u109 109),Z2610,Z2610⟩,⟨Z3579,Z6912,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z6976,(R u65 Z22 65)⟩,⟨Z899,(R Z4732 u126 126),Z7725,Z899⟩,⟨Z1813,(R Z5186 u86 86),Z1813,Z1813⟩,⟨Z2668,(R Z5831 u109 109),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3858,(R (R Z7199 u16 16) u47 47),(R u65 Z207 65)⟩,⟨Z1137,(R (R (R Z4811 u78 78) u91 91) u126 126),Z1137,Z1137⟩,⟨Z1973,(R (R Z5320 u91 91) u112 112),Z1973,Z1973⟩,⟨(R u120 Z2893 120),(R Z6174 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4112 u124 124),(R Z7429 u16 16),(R u65 Z422 65)⟩,⟨Z1338,(R Z4916 u86 86),Z1338,Z1338⟩,⟨Z2175,(R (R Z5474 u91 91) u112 112),Z2175,Z2175⟩,⟨(R u57 Z3015 57),Z6453,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4368 u91 91),Z7567,(R u93 Z637 93)⟩,⟨(R u32 Z1562 32),(R Z5063 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5720,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3390,(R Z6716 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3716,(R (R Z7033 u46 46) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,(R (R Z4751 u78 78) u86 86),(R (R Z7763 u46 46) u47 47),Z956⟩,⟨(R u68 Z1848 68),(R (R Z5219 u91 91) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R (R Z5872 u124 124) u126 126),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3880,(R Z7284 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨Z1177,(R Z4853 u78 78),Z1177,Z1177⟩,⟨Z2014,Z5376,Z2014,Z2014⟩,⟨(R u120 Z2909 120),Z6242,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z476,(R Z4170 u86 86),(R Z7447 u16 16),Z476⟩,⟨(R u32 Z1395 32),(R Z4949 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,(R (R Z5496 u91 91) u124 124),Z2198,Z2198⟩,⟨(R Z3180 u64 64),Z6510,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4578 u124 124),(R Z7604 u64 64),(R (R Z730 u16 16) u47 47)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5087 u86 86),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R Z2452 u112 112),(R (R Z5750 u124 124) u126 126),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3456,(R Z6791 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3739,(R Z7080 u16 16),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R Z4772 u78 78),(R (R Z7827 u46 46) u47 47),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R Z5269 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),(R Z6018 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z327,(R (R Z3990 u78 78) u91 91),(R Z7352 u64 64),Z327⟩,⟨(R u57 Z1245 57),(R (R Z4874 u78 78) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2062 120),Z5407,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2934 121),(R Z6326 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4246 u126 126),(R (R Z7467 u16 16) u64 64),(R Z540 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5001,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2233,Z5666,Z2233,Z2233⟩,⟨Z3256,(R Z6554 u46 46),Z3256,Z3256⟩⟩,⟨⟨Z748,(R (R Z4624 u109 109) u112 112),Z7647,Z748⟩,⟨Z1720,(R (R Z5131 u86 86) u112 112),Z1720,Z1720⟩,⟨Z2582,(R (R Z5772 u112 112) u126 126),Z2582,Z2582⟩,⟨Z3528,(R Z6852 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,(R Z7163 u46 46),(R u68 Z166 68)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R (R Z4791 u78 78) u109 109),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1954,(R Z5291 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2820 53),Z6094,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4050 u86 86),(R Z7406 u16 16),(R u68 Z367 68)⟩,⟨Z1317,(R (R Z4895 u78 78) u124 124),Z1317,Z1317⟩,⟨Z2136,(R Z5455 u91 91),Z2136,Z2136⟩,⟨(R u57 Z2954 57),(R Z6390 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4305 u126 126),(R (R Z7484 u16 16) u46 46),(R u68 Z583 68)⟩,⟨(R u32 Z1511 32),(R Z5026 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2254,(R Z5692 u112 112),Z2254,Z2254⟩,⟨Z3341,(R Z6642 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z811,Z4690,Z7688,Z811⟩,⟨Z1762,(R Z5160 u86 86),Z1762,Z1762⟩,⟨Z2634,(R (R Z5800 u112 112) u126 126),Z2634,Z2634⟩,⟨Z3614,(R Z6928 u46 46),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z6937 u16 16),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R Z4704 u126 126),(R Z7701 u46 46),(R u65 Z845 65)⟩,⟨Z1782,(R (R (R Z5169 u86 86) u109 109) u124 124),Z1782,Z1782⟩,⟨Z2647,(R (R Z5814 u124 124) u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z171 68),Z3800,(R Z7184 u46 46),(R u68 Z171 68)⟩,⟨Z1087,(R (R Z4797 u78 78) u126 126),Z1087,Z1087⟩,⟨Z1962,(R Z5301 u126 126),Z1962,Z1962⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6114,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4076,(R Z7418 u16 16),(R u68 Z378 68)⟩,⟨Z1327,(R (R Z4903 u78 78) u126 126),Z1327,Z1327⟩,⟨(R Z2157 u46 46),(R (R Z5462 u91 91) u126 126),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2982 121),Z6409,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4326 u91 91),Z7501,(R u68 Z592 68)⟩,⟨(R u32 Z1516 32),(R Z5036 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2264,(R Z5706 u124 124),Z2264,Z2264⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z6991 u64 64),(R u65 Z28 65)⟩,⟨(R Z915 u86 86),(R Z4739 u78 78),(R Z7737 u46 46),(R Z915 u86 86)⟩,⟨Z1818,(R Z5200 u109 109),Z1818,Z1818⟩,⟨(R Z2689 u56 56),(R Z5842 u112 112),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z218 65),Z3863,(R Z7237 u64 64),(R u65 Z218 65)⟩,⟨Z1157,(R (R Z4841 u78 78) u109 109),Z1157,Z1157⟩,⟨Z1984,(R Z5356 u112 112),Z1984,Z1984⟩,⟨(R u120 Z2898 120),Z6193,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4122 u86 86),(R Z7435 u16 16),(R u65 Z431 65)⟩,⟨Z1347,(R Z4922 u91 91),Z1347,Z1347⟩,⟨Z2180,(R (R (R Z5481 u91 91) u109 109) u112 112),Z2180,Z2180⟩,⟨Z3060,Z6470,Z3060,Z3060⟩⟩,⟨⟨Z660,(R Z4502 u124 124),Z7578,Z660⟩,⟨(R Z1579 u29 29),(R (R Z5071 u86 86) u126 126),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R Z5729 u109 109) u124 124),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3418,Z6740,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3724,(R Z7068 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4758 u78 78) u86 86),(R Z7787 u46 46),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5251 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z5970 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z289,Z3885,(R Z7297 u16 16),Z289⟩,⟨Z1182,(R (R Z4860 u78 78) u109 109),Z1182,Z1182⟩,⟨Z2024,(R Z5387 u124 124),Z2024,Z2024⟩,⟨(R u57 Z2917 57),(R Z6278 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4194 u91 91),(R (R Z7452 u16 16) u64 64),(R Z492 u78 78)⟩,⟨(R u32 Z1401 32),(R (R Z4959 u91 91) u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2217,(R Z5502 u91 91),Z2217,Z2217⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6521 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z736,(R Z4594 u112 112),(R (R Z7629 u46 46) u64 64),Z736⟩,⟨(R u1 Z1663 1),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5755,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z6819,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3760,Z7118,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R (R Z4777 u78 78) u112 112),(R (R Z7843 u46 46) u47 47),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5276,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z6038,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z333,(R (R Z4020 u78 78) u109 109),(R Z7369 u64 64),Z333⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2083,(R Z5416 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R (R Z6346 u16 16) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4266,(R (R Z7473 u16 16) u64 64),Z546⟩,⟨(R u93 Z1478 93),(R Z5009 u124 124),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2238,(R Z5672 u109 109),Z2238,Z2238⟩,⟨(R Z3261 u125 125),(R Z6566 u64 64),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z753,(R Z4650 u112 112),Z7655,Z753⟩,⟨Z1735,(R Z5142 u86 86),Z1735,Z1735⟩,⟨Z2601,(R Z5781 u126 126),Z2601,Z2601⟩,⟨Z3543,(R (R Z6882 u47 47) u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R (R Z6942 u16 16) u46 46),(R u1 Z14 1)⟩,⟨Z864,Z4708,(R Z7711 u64 64),Z864⟩,⟨Z1790,(R (R (R Z5175 u86 86) u112 112) u124 124),Z1790,Z1790⟩,⟨Z2659,(R (R Z5818 u109 109) u112 112),Z2659,Z2659⟩⟩,⟨⟨Z175,Z3823,(R Z7191 u16 16),Z175⟩,⟨Z1095,(R (R Z4803 u78 78) u91 91),Z1095,Z1095⟩,⟨Z1966,(R (R Z5310 u124 124) u126 126),Z1966,Z1966⟩,⟨(R u117 Z2845 117),Z6142,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4088,(R (R Z7422 u16 16) u64 64),(R u1 Z392 1)⟩,⟨Z1331,(R Z4909 u86 86),Z1331,Z1331⟩,⟨Z2164,(R (R Z5466 u91 91) u112 112),Z2164,Z2164⟩,⟨(R u57 Z3002 57),Z6422,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z601,(R Z4346 u91 91),Z7517,Z601⟩,⟨Z1520,(R Z5041 u112 112),Z1520,Z1520⟩,⟨(R Z2290 u112 112),(R Z5710 u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3375,(R Z6686 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7008 u64 64),(R u65 Z32 65)⟩,⟨Z935,(R (R Z4743 u78 78) u109 109),(R Z7747 u64 64),Z935⟩,⟨(R u4 Z1828 4),(R Z5210 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2693 120),(R (R Z5852 u112 112) u126 126),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z242,Z3873,(R Z7253 u46 46),Z242⟩,⟨Z1163,(R (R Z4846 u78 78) u124 124),Z1163,Z1163⟩,⟨Z2004,(R Z5365 u109 109),Z2004,Z2004⟩,⟨(R u120 Z2902 120),Z6214,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z452,(R Z4146 u86 86),(R (R Z7440 u16 16) u46 46),Z452⟩,⟨Z1355,(R Z4930 u112 112),Z1355,Z1355⟩,⟨Z2184,(R (R Z5487 u91 91) u109 109),Z2184,Z2184⟩,⟨(R Z3075 u64 64),Z6486,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4530,(R Z7587 u64 64),(R Z677 u46 46)⟩,⟨Z1599,(R Z5077 u86 86),Z1599,Z1599⟩,⟨Z2445,(R Z5733 u112 112),Z2445,Z2445⟩,⟨Z3425,(R Z6783 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R Z7072 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4762 u78 78) u86 86),(R (R Z7793 u46 46) u64 64),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5258,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),Z5986,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,(R Z3975 u78 78),(R (R Z7304 u16 16) u47 47),Z302⟩,⟨(R Z1205 u56 56),(R (R Z4866 u78 78) u126 126),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2029,(R (R Z5394 u109 109) u124 124),Z2029,Z2029⟩,⟨(R u57 Z2922 57),(R Z6302 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z514,Z4214,(R (R Z7457 u16 16) u46 46),Z514⟩,⟨(R u32 Z1412 32),(R Z4965 u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2223,Z5653,Z2223,Z2223⟩,⟨(R Z3237 u47 47),Z6537,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z740,(R Z4609 u124 124),(R Z7640 u47 47),Z740⟩,⟨(R u65 Z1694 65),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5760,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,Z6831,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,Z7128,(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R (R Z4782 u78 78) u126 126),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u68 Z1015 68)⟩,⟨Z1931,Z5280,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6058,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4028 u78 78),(R (R Z7394 u46 46) u64 64),(R u4 Z341 4)⟩,⟨Z1300,(R (R Z4884 u78 78) u112 112),Z1300,Z1300⟩,⟨(R u57 Z2100 57),(R Z5445 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),Z6361,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4282 u109 109),(R Z7477 u16 16),(R u4 Z560 4)⟩,⟨(R u93 Z1487 93),(R Z5013 u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,Z5679,Z2242,Z2242⟩,⟨Z3319,(R Z6598 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z757,(R (R Z4663 u112 112) u124 124),(R Z7672 u64 64),Z757⟩,⟨Z1744,(R (R Z5150 u86 86) u112 112),Z1744,Z1744⟩,⟨Z2607,(R Z5788 u126 126),Z2607,Z2607⟩,⟨Z3574,(R Z6902 u16 16),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z6967 u46 46),(R u1 Z18 1)⟩,⟨Z885,(R (R Z4724 u124 124) u126 126),(R Z7722 u64 64),Z885⟩,⟨Z1802,(R (R Z5181 u86 86) u126 126),Z1802,Z1802⟩,⟨Z2663,(R (R Z5825 u109 109) u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R Z7196 u16 16),(R u1 Z186 1)⟩,⟨Z1129,(R (R Z4807 u78 78) u91 91),Z1129,Z1129⟩,⟨Z1970,(R Z5317 u91 91),Z1970,Z1970⟩,⟨(R u120 Z2890 120),Z6162,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4100,(R Z7426 u16 16),(R u65 Z415 65)⟩,⟨Z1335,(R (R Z4913 u86 86) u109 109),Z1335,Z1335⟩,⟨Z2171,(R (R Z5471 u91 91) u126 126),Z2171,Z2171⟩,⟨(R u57 Z3012 57),Z6442,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z614,(R Z4365 u91 91),(R Z7535 u46 46),Z614⟩,⟨(R u32 Z1559 32),(R (R Z5054 u124 124) u126 126),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5716,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3384,(R (R Z6698 u46 46) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3708,(R Z7027 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z942,(R (R Z4748 u78 78) u124 124),(R Z7759 u46 46),Z942⟩,⟨(R u4 Z1836 4),(R (R Z5214 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),(R (R Z5866 u124 124) u126 126),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z250,Z3877,(R Z7262 u47 47),Z250⟩,⟨Z1169,(R Z4850 u78 78),Z1169,Z1169⟩,⟨Z2009,Z5372,Z2009,Z2009⟩,⟨(R u120 Z2906 120),(R Z6230 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z462,(R (R Z4158 u86 86) u109 109),(R Z7444 u16 16),Z462⟩,⟨Z1365,(R Z4937 u91 91),Z1365,Z1365⟩,⟨Z2188,(R (R (R Z5492 u91 91) u112 112) u126 126),Z2188,Z2188⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6498,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z717,Z4566,(R Z7596 u64 64),Z717⟩,⟨(R u32 Z1611 32),(R Z5082 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z5740 u124 124),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3441,(R Z6788 u16 16),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R Z7077 u16 16),(R u4 Z144 4)⟩,⟨(R u4 Z986 4),(R (R Z4767 u78 78) u86 86),(R (R Z7812 u46 46) u47 47),(R u4 Z986 4)⟩,⟨(R u53 Z1877 53),(R Z5266 u126 126),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2745 117),Z6006,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z316,(R Z3982 u78 78),(R Z7342 u64 64),Z316⟩,⟨Z1235,(R Z4870 u78 78),Z1235,Z1235⟩,⟨(R Z2053 u56 56),(R (R Z5401 u112 112) u126 126),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2930 121),(R Z6314 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z520,(R Z4227 u112 112),(R Z7462 u16 16),Z520⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z4995 u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2228,Z5663,Z2228,Z2228⟩,⟨Z3245,Z6549,Z3245,Z3245⟩⟩,⟨⟨Z745,(R Z4616 u126 126),Z7644,Z745⟩,⟨Z1706,(R Z5128 u86 86),Z1706,Z1706⟩,⟨Z2560,(R (R Z5766 u109 109) u126 126),Z2560,Z2560⟩,⟨Z3506,(R Z6844 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R Z7141 u46 46),(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R Z4788 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1949 u46 46),(R (R Z5285 u109 109) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),Z6078,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4040 u78 78) u124 124),(R Z7401 u16 16),(R u68 Z361 68)⟩,⟨Z1311,(R (R Z4891 u78 78) u124 124),Z1311,Z1311⟩,⟨(R u121 Z2123 121),(R (R Z5451 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z6378,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4302 u124 124),(R Z7481 u16 16),(R u68 Z577 68)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5019 u126 126),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2248,(R Z5687 u112 112),Z2248,Z2248⟩,⟨Z3331,(R Z6626 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4682 u124 124),(R (R Z7684 u46 46) u64 64),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1755,(R (R Z5157 u86 86) u109 109),Z1755,Z1755⟩,⟨Z2611,(R Z5796 u112 112),Z2611,Z2611⟩,⟨Z3586,(R Z6913 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z6978 u46 46),(R u65 Z23 65)⟩,⟨Z905,(R (R Z4733 u78 78) u86 86),(R Z7726 u64 64),Z905⟩,⟨Z1814,(R (R (R Z5190 u86 86) u124 124) u126 126),Z1814,Z1814⟩,⟨Z2670,(R (R (R Z5835 u109 109) u124 124) u126 126),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z3859,(R (R Z7201 u16 16) u64 64),(R u65 Z208 65)⟩,⟨Z1146,(R (R Z4812 u78 78) u91 91),Z1146,Z1146⟩,⟨Z1974,(R (R Z5324 u91 91) u124 124),Z1974,Z1974⟩,⟨(R u120 Z2894 120),Z6178,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4114 u126 126),(R (R Z7430 u16 16) u46 46),(R u65 Z424 65)⟩,⟨Z1339,(R (R Z4918 u86 86) u124 124),Z1339,Z1339⟩,⟨Z2176,(R Z5476 u91 91),Z2176,Z2176⟩,⟨(R u121 Z3036 121),Z6454,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u93 Z639 93),Z4470,Z7568,(R u93 Z639 93)⟩,⟨(R u32 Z1563 32),(R Z5064 u86 86),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2320 u46 46),(R Z5722 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,(R Z6727 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,(R (R Z7035 u47 47) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4752 u78 78) u86 86),(R (R Z7765 u46 46) u64 64),(R Z964 u91 91)⟩,⟨(R u68 Z1851 68),(R (R Z5220 u91 91) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z5954,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3881,(R (R Z7287 u46 46) u47 47),(R Z277 u86 86)⟩,⟨Z1178,(R Z4854 u78 78),Z1178,Z1178⟩,⟨Z2018,(R Z5379 u124 124),Z2018,Z2018⟩,⟨(R u120 Z2910 120),Z6246,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z482,(R (R Z4178 u86 86) u124 124),(R Z7448 u16 16),Z482⟩,⟨Z1396,(R Z4950 u126 126),Z1396,Z1396⟩,⟨(R Z2210 u47 47),(R (R Z5497 u91 91) u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6514,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z732,(R Z4579 u124 124),(R Z7622 u64 64),Z732⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5090 u86 86) u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5751 u124 124),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3467,(R (R Z6792 u16 16) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3741,(R (R Z7081 u16 16) u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R Z4773 u78 78),(R (R Z7829 u46 46) u64 64),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R Z5270 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6022,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z328,(R Z4004 u78 78),Z7353,Z328⟩,⟨(R u57 Z1250 57),(R Z4875 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2066 120),(R Z5409 u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2936 121),(R Z6330 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z541,(R Z4248 u126 126),(R Z7468 u16 16),Z541⟩,⟨(R (R Z1446 u96 96) u124 124),Z5002,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2234,Z5667,Z2234,Z2234⟩,⟨Z3257,(R Z6557 u47 47),Z3257,Z3257⟩⟩,⟨⟨Z749,(R Z4626 u109 109),(R Z7648 u46 46),Z749⟩,⟨Z1723,(R (R Z5135 u86 86) u124 124),Z1723,Z1723⟩,⟨Z2585,(R Z5773 u112 112),Z2585,Z2585⟩,⟨Z3531,(R Z6855 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R (R Z7167 u46 46) u47 47),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R Z4792 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1955,(R (R Z5295 u112 112) u124 124),Z1955,Z1955⟩,⟨(R u53 Z2821 53),(R Z6098 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4052 u86 86),(R (R Z7407 u16 16) u46 46),(R u68 Z371 68)⟩,⟨Z1320,(R (R Z4896 u78 78) u126 126),Z1320,Z1320⟩,⟨Z2138,(R (R Z5456 u91 91) u109 109),Z2138,Z2138⟩,⟨(R u57 Z2955 57),Z6394,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4306 u126 126),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u68 Z586 68)⟩,⟨(R u32 Z1512 32),(R Z5027 u126 126),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2255,(R Z5695 u124 124),Z2255,Z2255⟩,⟨Z3351,Z6646,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4692,Z7689,(R u1 Z814 1)⟩,⟨Z1763,(R (R Z5162 u86 86) u124 124),Z1763,Z1763⟩,⟨Z2635,(R Z5801 u112 112),Z2635,Z2635⟩,⟨Z3615,(R Z6933 u16 16),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3625,(R Z6939 u16 16),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4705,(R Z7702 u47 47),(R u65 Z849 65)⟩,⟨Z1787,(R (R (R Z5170 u86 86) u109 109) u126 126),Z1787,Z1787⟩,⟨Z2648,(R Z5815 u124 124),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z172 68),Z3801,(R Z7188 u16 16),(R u68 Z172 68)⟩,⟨Z1088,(R Z4798 u78 78),Z1088,Z1088⟩,⟨Z1963,Z5302,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6122,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4078,(R (R Z7419 u16 16) u46 46),(R u68 Z379 68)⟩,⟨Z1328,(R Z4904 u86 86),Z1328,Z1328⟩,⟨(R Z2159 u46 46),(R Z5463 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,Z6410,Z2999,Z2999⟩⟩,⟨⟨Z595,(R Z4330 u91 91),Z7502,Z595⟩,⟨Z1517,(R Z5037 u112 112),Z1517,Z1517⟩,⟨Z2266,(R Z5707 u126 126),Z2266,Z2266⟩,⟨Z3359,(R Z6674 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R Z6998 u47 47),(R u65 Z29 65)⟩,⟨(R Z916 u86 86),(R Z4740 u78 78),(R Z7738 u47 47),(R Z916 u86 86)⟩,⟨(R u4 Z1822 4),(R Z5205 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R (R Z5845 u112 112) u126 126),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z219 65),Z3864,Z7238,(R u65 Z219 65)⟩,⟨Z1158,(R (R Z4842 u78 78) u112 112),Z1158,Z1158⟩,⟨(R Z1998 u47 47),(R Z5360 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2899 120),Z6194,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z436,(R Z4126 u86 86),(R Z7436 u16 16),Z436⟩,⟨Z1349,Z4927,Z1349,Z1349⟩,⟨Z2181,(R (R Z5483 u91 91) u109 109),Z2181,Z2181⟩,⟨Z3072,Z6474,Z3072,Z3072⟩⟩,⟨⟨Z669,Z4518,Z7580,Z669⟩,⟨(R u93 Z1593 93),(R Z5072 u86 86),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R Z5730 u109 109) u126 126),(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R (R Z2399 u78 78) u109 109) u126 126)⟩,⟨Z3420,(R Z6764 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R Z7069 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R (R Z4759 u78 78) u86 86),(R Z7788 u47 47),Z970⟩,⟨(R u68 Z1860 68),(R Z5255 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z5974,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z290,Z3886,(R Z7298 u16 16),Z290⟩,⟨Z1183,(R (R Z4861 u78 78) u112 112),Z1183,Z1183⟩,⟨Z2026,(R Z5388 u126 126),Z2026,Z2026⟩,⟨(R u57 Z2918 57),Z6286,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,(R Z4196 u91 91),(R Z7453 u16 16),Z493⟩,⟨(R u32 Z1405 32),(R Z4960 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2220,(R (R (R Z5506 u91 91) u124 124) u126 126),Z2220,Z2220⟩,⟨(R Z3233 u64 64),Z6526,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z737,Z4598,(R (R Z7631 u47 47) u64 64),Z737⟩,⟨Z1680,(R (R (R Z5095 u86 86) u91 91) u112 112),Z1680,Z1680⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5756,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z6825 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,Z7120,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4778 u78 78),(R (R Z7845 u46 46) u64 64),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z5277 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),(R Z6042 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,(R (R Z4024 u78 78) u112 112),(R Z7387 u64 64),Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2086 57),(R Z5417 u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z6350,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4270,(R Z7474 u16 16),(R u4 Z548 4)⟩,⟨(R u93 Z1479 93),(R Z5010 u126 126),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2239,(R Z5673 u112 112),Z2239,Z2239⟩,⟨(R Z3263 u125 125),Z6574,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z754,(R Z4652 u112 112),(R Z7656 u46 46),Z754⟩,⟨Z1736,(R (R Z5145 u86 86) u124 124),Z1736,Z1736⟩,⟨Z2602,Z5782,Z2602,Z2602⟩,⟨Z3550,(R Z6886 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R (R Z6943 u16 16) u47 47),(R u1 Z15 1)⟩,⟨Z877,(R (R Z4721 u124 124) u126 126),Z7713,Z877⟩,⟨Z1791,(R (R (R Z5176 u86 86) u112 112) u126 126),Z1791,Z1791⟩,⟨Z2660,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R Z7192 u16 16),(R u1 Z176 1)⟩,⟨Z1098,(R (R Z4804 u78 78) u91 91),Z1098,Z1098⟩,⟨Z1967,(R Z5311 u124 124),Z1967,Z1967⟩,⟨(R u117 Z2846 117),Z6146,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4090 u109 109),(R Z7423 u16 16),(R u1 Z395 1)⟩,⟨Z1332,(R Z4910 u86 86),Z1332,Z1332⟩,⟨Z2166,(R Z5467 u91 91),Z2166,Z2166⟩,⟨(R u57 Z3003 57),Z6426,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z603,(R (R Z4358 u91 91) u124 124),(R Z7521 u64 64),Z603⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R Z5044 u124 124),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R (R Z2291 u112 112) u124 124),Z5711,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3376,(R (R Z6690 u46 46) u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7015 u64 64),(R u65 Z33 65)⟩,⟨Z938,(R (R Z4744 u78 78) u112 112),(R Z7750 u46 46),Z938⟩,⟨(R u4 Z1831 4),(R Z5211 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2699 120),Z5856,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z243,Z3874,(R Z7254 u47 47),Z243⟩,⟨Z1165,(R (R Z4847 u78 78) u126 126),Z1165,Z1165⟩,⟨Z2005,(R Z5366 u112 112),Z2005,Z2005⟩,⟨(R u120 Z2903 120),(R Z6218 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z453,(R Z4150 u86 86),(R (R Z7441 u16 16) u47 47),Z453⟩,⟨Z1358,(R Z4934 u124 124),Z1358,Z1358⟩,⟨Z2185,(R (R Z5488 u91 91) u112 112),Z2185,Z2185⟩,⟨(R Z3077 u64 64),(R Z6490 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4542 u124 124),Z7588,(R (R Z678 u16 16) u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5079 u86 86),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2446,(R (R Z5735 u112 112) u124 124),Z2446,Z2446⟩,⟨Z3427,(R Z6784 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3730,(R Z7073 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4763 u78 78) u86 86),(R (R Z7795 u47 47) u64 64),(R u4 Z980 4)⟩,⟨Z1865,Z5259,Z1865,Z1865⟩,⟨(R u117 Z2741 117),Z5989,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z303,(R Z3976 u78 78),(R (R Z7306 u16 16) u64 64),Z303⟩,⟨(R u120 Z1215 120),(R Z4867 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2030,(R (R Z5395 u109 109) u126 126),Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z6306 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z515,Z4219,(R (R Z7458 u16 16) u47 47),Z515⟩,⟨(R u32 Z1413 32),Z4991,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2224,Z5654,Z2224,Z2224⟩,⟨Z3242,Z6541,Z3242,Z3242⟩⟩,⟨⟨Z741,(R Z4610 u124 124),Z7641,Z741⟩,⟨(R u65 Z1698 65),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5761 u109 109) u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z6835 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R Z7133 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R Z4783 u78 78),(R (R Z7851 u46 46) u64 64),(R u68 Z1016 68)⟩,⟨Z1937,(R Z5282 u124 124),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6061,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4029 u78 78),(R (R Z7396 u47 47) u64 64),(R u4 Z346 4)⟩,⟨Z1302,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2112 121),(R (R Z5446 u91 91) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2948 57),Z6362,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R (R Z7478 u16 16) u64 64),(R u4 Z561 4)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5014 u112 112),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2243,(R (R Z5680 u109 109) u112 112),Z2243,Z2243⟩,⟨Z3323,Z6602,Z3323,Z3323⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4666 u112 112) u126 126),(R Z7677 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨Z1746,(R Z5151 u86 86),Z1746,Z1746⟩,⟨Z2608,(R (R Z5789 u109 109) u112 112),Z2608,Z2608⟩,⟨Z3575,Z6904,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z6970 u64 64),(R u65 Z20 65)⟩,⟨Z887,(R Z4726 u124 124),(R Z7723 u46 46),Z887⟩,⟨Z1803,(R Z5182 u86 86),Z1803,Z1803⟩,⟨Z2665,(R (R Z5826 u109 109) u126 126),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3840,(R Z7197 u16 16),(R u65 Z202 65)⟩,⟨Z1134,(R (R Z4808 u78 78) u91 91),Z1134,Z1134⟩,⟨Z1971,(R Z5318 u91 91),Z1971,Z1971⟩,⟨(R u120 Z2891 120),(R Z6166 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4104,(R Z7427 u16 16),(R u65 Z418 65)⟩,⟨Z1336,(R (R Z4914 u86 86) u112 112),Z1336,Z1336⟩,⟨Z2173,(R Z5472 u91 91),Z2173,Z2173⟩,⟨(R u57 Z3013 57),(R Z6446 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4366 u91 91),(R (R Z7561 u46 46) u47 47),(R Z620 u29 29)⟩,⟨(R u32 Z1560 32),(R Z5055 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5718 u112 112),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3385,(R (R Z6706 u47 47) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,(R Z7030 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z944,(R (R Z4749 u78 78) u126 126),(R Z7760 u47 47),Z944⟩,⟨(R u4 Z1837 4),(R (R Z5215 u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R Z5867 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3878,(R Z7264 u64 64),Z251⟩,⟨Z1172,(R (R Z4851 u78 78) u109 109),Z1172,Z1172⟩,⟨Z2010,Z5373,Z2010,Z2010⟩,⟨(R u120 Z2907 120),(R Z6234 u16 16),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z464,(R Z4166 u86 86),(R Z7445 u16 16),Z464⟩,⟨Z1366,Z4941,Z1366,Z1366⟩,⟨Z2189,(R (R Z5493 u91 91) u112 112),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6502,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z719,Z4567,(R Z7601 u46 46),Z719⟩,⟨(R u32 Z1617 32),(R (R Z5085 u86 86) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z5744 u124 124),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3446,(R (R Z6789 u16 16) u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,(R (R Z7078 u16 16) u46 46),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R Z4768 u78 78),(R Z7824 u47 47),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z5267,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6010,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z317,(R Z3986 u78 78),Z7343,Z317⟩,⟨(R u57 Z1239 57),(R Z4871 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2059 120),(R Z5402 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2932 121),(R Z6318 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z523,Z4230,(R Z7463 u16 16),Z523⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z4999 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2230,(R Z5664 u109 109),Z2230,Z2230⟩,⟨Z3247,Z6550,Z3247,Z3247⟩⟩,⟨⟨Z746,Z4620,Z7645,Z746⟩,⟨Z1712,(R Z5129 u86 86),Z1712,Z1712⟩,⟨Z2576,(R Z5767 u109 109),Z2576,Z2576⟩,⟨Z3521,(R Z6845 u47 47),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R Z7144 u64 64),(R u68 Z164 68)⟩,⟨(R Z1044 u29 29),(R Z4789 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1951,(R (R Z5289 u109 109) u124 124),Z1951,Z1951⟩,⟨(R u53 Z2818 53),(R Z6086 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4044 u78 78) u126 126),(R Z7402 u16 16),(R u68 Z365 68)⟩,⟨Z1312,(R (R Z4892 u78 78) u126 126),Z1312,Z1312⟩,⟨(R u121 Z2125 121),(R (R Z5452 u91 91) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z6382,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4303 u124 124),(R (R Z7482 u16 16) u64 64),(R u68 Z580 68)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5020,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2249,(R (R Z5690 u112 112) u124 124),Z2249,Z2249⟩,⟨Z3337,Z6634,Z3337,Z3337⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4683 u124 124),(R (R Z7686 u47 47) u64 64),(R (R Z809 u96 96) u112 112)⟩,⟨Z1760,(R (R Z5158 u86 86) u112 112),Z1760,Z1760⟩,⟨Z2613,(R Z5797 u112 112),Z2613,Z2613⟩,⟨Z3611,(R Z6916 u64 64),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z6981 u64 64),(R u65 Z24 65)⟩,⟨(R Z911 u86 86),(R Z4734 u78 78),(R (R Z7727 u46 46) u47 47),(R Z911 u86 86)⟩,⟨Z1815,(R (R Z5191 u86 86) u124 124),Z1815,Z1815⟩,⟨Z2675,(R (R Z5836 u109 109) u124 124),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z212 65),Z3860,Z7217,(R u65 Z212 65)⟩,⟨Z1151,(R Z4838 u78 78),Z1151,Z1151⟩,⟨Z1975,(R (R Z5325 u91 91) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2895 120),Z6182,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4116 u126 126),(R (R Z7431 u16 16) u47 47),(R u65 Z427 65)⟩,⟨Z1340,(R (R Z4919 u86 86) u126 126),Z1340,Z1340⟩,⟨Z2177,(R (R Z5478 u91 91) u124 124),Z2177,Z2177⟩,⟨(R u121 Z3037 121),Z6458,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4474,(R Z7574 u46 46),(R (R Z647 u78 78) u109 109)⟩,⟨Z1571,(R (R Z5066 u86 86) u112 112),Z1571,Z1571⟩,⟨(R (R (R Z2395 u109 109) u112 112) u126 126),(R Z5723 u126 126),(R (R (R Z2395 u109 109) u112 112) u126 126),(R (R (R Z2395 u109 109) u112 112) u126 126)⟩,⟨Z3413,(R Z6730 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R Z7036 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z7767 u47 47) u64 64),Z966⟩,⟨(R u68 Z1853 68),(R Z5221 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z5958,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3882,(R (R Z7289 u46 46) u64 64),(R (R Z279 u78 78) u86 86)⟩,⟨Z1179,(R (R Z4856 u78 78) u124 124),Z1179,Z1179⟩,⟨Z2020,Z5381,Z2020,Z2020⟩,⟨(R u120 Z2911 120),Z6250,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4182 u86 86) u126 126),(R (R Z7449 u16 16) u46 46),(R Z487 u78 78)⟩,⟨Z1398,(R Z4955 u91 91),Z1398,Z1398⟩,⟨(R Z2212 u47 47),(R Z5498 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6517 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z733,(R Z4582 u126 126),(R Z7623 u46 46),Z733⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5091 u86 86) u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2476 u16 16) u46 46) u47 47),(R Z5752 u126 126),(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R (R Z2476 u16 16) u46 46) u47 47)⟩,⟨Z3488,Z6796,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,Z7108,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4774 u78 78),(R (R Z7831 u47 47) u64 64),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5271,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,(R Z6026 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z329,(R Z4008 u78 78),(R Z7359 u47 47),Z329⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u120 Z2068 120),(R Z5410 u126 126),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2937 121),(R (R Z6334 u16 16) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4250,(R Z7469 u16 16),(R Z543 u91 91)⟩,⟨(R u93 Z1474 93),Z5003,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2235,(R Z5669 u124 124),Z2235,Z2235⟩,⟨(R Z3258 u125 125),(R Z6558 u47 47),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z750,(R (R Z4638 u109 109) u124 124),(R Z7649 u47 47),Z750⟩,⟨Z1726,(R Z5137 u86 86),Z1726,Z1726⟩,⟨Z2598,(R Z5776 u124 124),Z2598,Z2598⟩,⟨Z3534,(R Z6874 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3795,(R (R Z7169 u46 46) u64 64),(R u68 Z168 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z4793 u78 78),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1957,(R (R Z5296 u112 112) u126 126),Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z6102,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4056,(R (R Z7410 u16 16) u64 64),(R u68 Z372 68)⟩,⟨Z1322,(R Z4897 u78 78),Z1322,Z1322⟩,⟨Z2140,(R (R Z5457 u91 91) u112 112),Z2140,Z2140⟩,⟨(R u57 Z2956 57),(R Z6398 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4307 u126 126),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u68 Z587 68)⟩,⟨(R u32 Z1513 32),(R (R Z5029 u109 109) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2256,(R Z5700 u126 126),Z2256,Z2256⟩,⟨Z3352,Z6654,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),(R Z4698 u124 124),(R Z7693 u46 46),(R u1 Z817 1)⟩,⟨Z1764,(R (R Z5163 u86 86) u126 126),Z1764,Z1764⟩,⟨Z2639,Z5802,Z2639,Z2639⟩,⟨Z3616,(R Z6934 u16 16),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37835 ok37835)
