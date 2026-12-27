import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39083 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 999917874062229518) (lf 90117)) (node (lf 10846892702916925472774) (lf 126452763508820) (lf 8560226106682844512324) (lf 10846892702916925472774)) (node (lf 5167996939) (lf 1008905279020679220) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404901) (lf 1022413882503069718) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2885787659) (lf 3211625) (lf 8560226080294565445652) (lf 2885787659)) (node (lf 11142328842871013457934) (lf 1035953267547095140) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1712209) (lf 9371981929517390020684) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1022431475763118118) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 5637373957) (lf 990888685379911706) (lf 3422773267)) (node (lf 9002857884217955877012) (lf 1080976068271767580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917878962176198) (lf 1135032458745249876) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8121131061) (lf 127558584352872) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236565) (lf 1008905281503756340) (lf 103365099356196) (lf 18143888236565)) (node (lf 13356277955) (lf 918829987132964910) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 9298276031209849946212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162371) (lf 14899314700) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3490125) (lf 7969687075554907602964) (lf 1204363)) (node (lf 3825541157) (lf 1026938369496236037) (lf 990910679236673616) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 8855473082258443518004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150666052579047833768) (lf 1130506870898262042) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 84672461881366) (lf 9887580933094851559428)) (node (lf 1450033) (lf 1080990363466727526) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 8855401038958056620110) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 1022420481854636088) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 125351036682247) (lf 990899680496353306) (lf 83417800140907063963435012)) (node (lf 104465551376534) (lf 123151745450012) (lf 104465551376534) (lf 104465551376534)) (node (lf 103972048137830297584173080) (lf 1117010363385856086) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813711) (lf 112159112200268) (lf 7674728336952530599984) (lf 2214813711)) (node (lf 97926681115941660810297348) (lf 1135002771931168814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876195) (lf 1022401787203895308) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 990874390923231246) (lf 3326221) (lf 3326221)))) (node (node (node (lf 122887) (lf 3359063) (lf 6125057704176870785044) (lf 122887)) (node (lf 385067) (lf 123154362794074) (lf 385067) (lf 385067)) (node (lf 8117504253868195217548) (lf 9298086866831360507980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 1022420480244023328) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 3375485) (lf 101165136543766) (lf 783705509597364358)) (node (lf 417827) (lf 1144052852877934716) (lf 417827) (lf 417827)) (node (lf 8855446076609772716176) (lf 9150621001731984375886) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 1130531062436134972) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910037) (lf 139646432673799) (lf 990888685782564896) (lf 1677910037)) (node (lf 172627352502314) (lf 125351037190172) (lf 172627352502314) (lf 172627352502314)) (node (lf 1117015867454455960) (lf 1117015860944044122) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905574121688) (lf 999883789067042828) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6509830173) (lf 1117004866700378188) (lf 108863999754296) (lf 6509830173)) (node (lf 127008023109831) (lf 9298185929530488422446) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 1022399588314824718) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490079) (lf 6789122473134578204686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384583) (lf 3375457) (lf 990895282047123476) (lf 1384583)) (node (lf 15906250893) (lf 139646433181701) (lf 15906250893) (lf 15906250893)) (node (lf 122609573945547) (lf 9298122895628379537484) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389501029) (lf 1022420480512458788) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956877) (lf 112159246352389) (lf 6493974574551758274586) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 98961684070428) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 123151745499220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13651122103079349665842) (lf 15235334214) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14563877013) (lf 1080959577006932014) (lf 120959031050272) (lf 14563877013)) (node (lf 16980091061) (lf 1144039658134208540) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446862) (lf 1144052852273938522) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1139548161054703836) (lf 990893082486964236) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 55528894275619) (lf 1135020364721520718) (lf 127555966140476) (lf 55528894275619)) (node (lf 7047159881) (lf 9150503893848021368884) (lf 7047159881) (lf 7047159881)) (node (lf 1071983720075411622) (lf 1022408384810631188) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391797) (lf 999900281875922958) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 14899331086) (lf 286739)) (node (lf 11342766243) (lf 136347495596037) (lf 122060556238916) (lf 11342766243)) (node (lf 13893214411) (lf 1144013269855060020) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 124809334931478) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3391851) (lf 1044956069761974292) (lf 10403029131)) (node (lf 97318524477583) (lf 1080989262411497479) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434569) (lf 9372062994310682837068) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 16845684774) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 117653515763717) (lf 6936804518712649908250) (lf 14161191059)) (node (lf 12416606359) (lf 113255335444508) (lf 12416606359) (lf 12416606359)) (node (lf 999917328870719638) (lf 1135033558256894036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852564565) (lf 15571116136) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025429) (lf 1080962875676033076) (lf 101166210285606) (lf 33537051025429)) (node (lf 14161600707) (lf 7896134300734210031662) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 9298240003512342544486) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 5903624714399380570126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3457359) (lf 84672327663636) (lf 1597587)) (node (lf 7046897705) (lf 1035945571099918422) (lf 14765654096) (lf 7046897705)) (node (lf 121509793849541) (lf 9298239976024551850036) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 1022435873004388378) (lf 893003) (lf 893003))) (node (node (lf 9887797112474236461060) (lf 3473779) (lf 7231844335302459260950) (lf 9887797112474236461060)) (node (lf 7583703057) (lf 1144040758115811430) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556937) (lf 1026933971449757774) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 124809335210040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810731505810817156) (lf 126452897726492) (lf 114359544709146) (lf 810731505810817156)) (node (lf 8120639529) (lf 136347495596060) (lf 8120639529) (lf 8120639529)) (node (lf 123709622509769) (lf 9150611998930776129622) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295513) (lf 999880490532110348) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 157232310468630) (lf 112156226453509) (lf 108863462883376) (lf 157232310468630)) (node (lf 1026930679425286276) (lf 9371909855430677545006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1022418279878557708) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6493947546356924235790) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3178841) (lf 8560027921910960783380) (lf 1171591)) (node (lf 1400995) (lf 126450683035653) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898083468) (lf 1008918473160163404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 1022431475360464928) (lf 1958091) (lf 1958091))) (node (node (lf 927837190347636870) (lf 3473789) (lf 122058542596118) (lf 927837190347636870)) (node (lf 12148170899) (lf 95663149137948) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 9298239990318203011150) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367650955440) (lf 15235530942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797333) (lf 927837189676056622) (lf 7231952427191074488352) (lf 2214797333)) (node (lf 172626681348122) (lf 138546787336220) (lf 172626681348122) (lf 172626681348122)) (node (lf 1558295504352788506) (lf 1117018059967332442) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136904768684216) (lf 855771899526119436) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 123156108083344) (lf 1144026464598868044) (lf 14899675192) (lf 123156108083344)) (node (lf 8486466157489772093574) (lf 9150666020136072118318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 1022413881966198798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 7674566188674247294990) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3490145) (lf 120959030951956) (lf 1384581)) (node (lf 846773498378748044) (lf 1026943867054456837) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131406606508239) (lf 1080976068271882316) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980517101) (lf 1022431475628900388) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715085) (lf 138547391594503) (lf 7231844337501482516506) (lf 10805715085)) (node (lf 103915996995749) (lf 1026919677798285340) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713690646) (lf 136347495645268) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007219) (lf 124809469624400) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1135002772669693998) (lf 107762877497376) (lf 7969822190145161576596)) (node (lf 4094107697) (lf 1144040757645852700) (lf 4094107697) (lf 4094107697)) (node (lf 1144037465621446862) (lf 8855473106447699329120) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9335178535360133824700) (lf 999902480764993548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348927599102173188) (lf 1144027564110495822) (lf 120960239255632) (lf 10773348927599102173188)) (node (lf 15638012103) (lf 927840485325258804) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 1022425976996937748) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 882809990099271694) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 6789077440436839301140) (lf 1138821)) (node (lf 15503581351) (lf 138546787287047) (lf 127556503011396) (lf 15503581351)) (node (lf 13893197963) (lf 9150593965840568942644) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 16845553686) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3539307) (lf 5903651740395191353366) (lf 11476787339)) (node (lf 105015105904783) (lf 1135032458745249797) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 1008919572671791182) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1022425978875985968) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 8926216220) (lf 990895282449776666) (lf 12013756563)) (node (lf 12819259559) (lf 1026933971449659420) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769431) (lf 1144046255204073556) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 7231763265011608305676) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477261) (lf 1135006071204577332) (lf 999913477626265638) (lf 33537319477261)) (node (lf 55530505150531) (lf 9150512897748741242926) (lf 55530505150531) (lf 55530505150531)) (node (lf 8302034753247350751392) (lf 9372081023002843512934) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227913) (lf 999880490666328078) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3293521) (lf 855771900062990356) (lf 106501)) (node (lf 15637749927) (lf 1117010364258517078) (lf 14899937368) (lf 15637749927)) (node (lf 114912724033677) (lf 9372080995515052818484) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 138003608715290) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 3375481) (lf 999887088273063958) (lf 1171471)) (node (lf 16174686383) (lf 1135039056419192944) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 1135020364117262414) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 16845832248) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966248267908) (lf 136348368306204) (lf 14765211674) (lf 98966248267908)) (node (lf 12416622745) (lf 1008923970718318620) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043033) (lf 9371981935014948159574) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 82472767504396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1318945) (lf 1008918475777507404) (lf 1044956071641022512) (lf 1318945)) (node (lf 56630151028807) (lf 1080959575597465646) (lf 56630151028807) (lf 56630151028807)) (node (lf 64328208785445) (lf 1022431474018287628) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326231) (lf 7231817309306648477710) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3342681) (lf 91269397528596) (lf 204817)) (node (lf 12685025451) (lf 131950455947354) (lf 12685025451) (lf 12685025451)) (node (lf 44535523106831) (lf 1117004865827668044) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 124809469231136) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 3383707) (lf 999913476552523798) (lf 3288473615)) (node (lf 31339638579237) (lf 1026916379263352860) (lf 31339638579237) (lf 31339638579237)) (node (lf 117661905731730) (lf 117653784674388) (lf 117661905731730) (lf 117661905731730)) (node (lf 958547) (lf 1022435875822960708) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 95663149137927) (lf 855787294031314976) (lf 5972959257)) (node (lf 1024061) (lf 1080987063388209180) (lf 1024061) (lf 1024061)) (node (lf 15034196172) (lf 1117019159478976602) (lf 15034196172) (lf 15034196172)) (node (lf 208915598835820) (lf 990879888347234316) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 123156108083344) (lf 1008919575154917454) (lf 107764756545596) (lf 123156108083344)) (node (lf 5436416071) (lf 9372080992216517935150) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 124809334865934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 6936714440123032567822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3424613) (lf 7969876226739257507860) (lf 1646737)) (node (lf 1062952877562298508) (lf 1035951068658057312) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 122609439662223) (lf 8412724216084984234060) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 15235055652) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 98964972404764) (lf 990879889286758426) (lf 14027071633)) (node (lf 134702591025301) (lf 1135006070465789980) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1035951066443415636) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 124809335472216) (lf 1859795) (lf 1859795))) (node (node (lf 6107144219) (lf 927840488210939956) (lf 114359947362336) (lf 6107144219)) (node (lf 1441184869865881632) (lf 1135043453861691420) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 193520556769360) (lf 9372026976508780085344) (lf 193520556769360) (lf 193520556769360)) (node (lf 25636626550) (lf 990899679556829196) (lf 25636626550) (lf 25636626550))) (node (node (lf 125906229436579) (lf 8926216276) (lf 1802430) (lf 125906229436579)) (node (lf 14564335817) (lf 98962086985780) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 124809469132820) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440955) (lf 12751847438) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 6789095454835348815892) (lf 1138823)) (node (lf 3288670247) (lf 139647037456468) (lf 999917877820325958) (lf 3288670247)) (node (lf 42336231399437) (lf 8855464075059188760628) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 1022408385213284378) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7231817313704694988822) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 1144039658604183652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 1144027563506171982) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 1044959919931719728) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465171) (lf 123154228576284) (lf 936853186433122330) (lf 29139004465171)) (node (lf 104465954128038) (lf 1135020364117164060) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526426865689) (lf 1008923970718351446) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547829) (lf 5903624713299868942348) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478020867438799962124) (lf 1144013270459334708) (lf 101166881374256) (lf 10478020867438799962124)) (node (lf 55531042054213) (lf 1008901980485746734) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 9372081032898448162936) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195149) (lf 6789077437138304417806) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3424597) (lf 990879888884105236) (lf 1155205)) (node (lf 12416589993) (lf 1135024762902249558) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629957) (lf 8412643151291691417676) (lf 130306960629957) (lf 130306960629957)) (node (lf 13355938164704931299370) (lf 1022407286104293408) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 96216999387275) (lf 3473785) (lf 990888685111476246) (lf 96216999387275)) (node (lf 16174686353) (lf 1144050653720461432) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 9371954909019137376334) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191877809) (lf 1022435875286089788) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659287) (lf 138546786828295) (lf 990882088712699936) (lf 14429659287)) (node (lf 136901614280873) (lf 1117010363385823260) (lf 136901614280873) (lf 136901614280873)) (node (lf 1008925627905540248) (lf 9298276023513268551766) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 855768600991186956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6509830173) (lf 1035940073541779532) (lf 103366441533496) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 8412724199592309817390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 1044959917515800588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522845) (lf 8559982882616152113166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 7969822183543728963604) (lf 79791760605869320014184452)) (node (lf 12685025445) (lf 138546787336197) (lf 12685025445) (lf 12685025445)) (node (lf 12322920481182758551566) (lf 8265105227498765598796) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941613) (lf 16845635616) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3506559) (lf 14899396630) (lf 5435957261)) (node (lf 31339638464533) (lf 1135002771930857500) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1080981565829988436) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 1022431477910601798) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 95666437832750) (lf 8560136014899087638560) (lf 12416393367)) (node (lf 4094074909) (lf 1035953265466703900) (lf 4094074909) (lf 4094074909)) (node (lf 123710025162959) (lf 1135039055815114842) (lf 123710025162959) (lf 123710025162959)) (node (lf 1711436585663037500) (lf 90169349013516) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11208532131) (lf 1026933973798649934) (lf 990910677894496316) (lf 11208532131)) (node (lf 5973286981) (lf 918833286070501428) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 16845488142) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 91268994875406) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454317793767374980) (lf 3408231) (lf 990900779605344276) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 1135030260460388448) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 9150611993433217990732) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941709) (lf 1130506871703568422) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 112155286536199) (lf 6936714446720102334490) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 963882476215304220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 1144037459110920276) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 16846094424) (lf 2007157) (lf 2007157))) (node (node (lf 1269906) (lf 963869285229969460) (lf 14899478560) (lf 1269906)) (node (lf 1441184869865881632) (lf 8264952088618760306734) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1585320401054597152) (lf 9298194966416557129828) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511707358) (lf 990906276626694156) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 8412526037914533249156) (lf 125351037140997) (lf 999907982081310788) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1116991671688134708) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 1022401787874983958) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 990900779202691086) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 118756785979406) (lf 90119)) (node (lf 88859811084653856798556166) (lf 126452897726548) (lf 114362363281476) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1035926877187555380) (lf 6107553867) (lf 6107553867)) (node (lf 136904835916005) (lf 1022425977131155478) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5033287691) (lf 3309929) (lf 114359142055956) (lf 5033287691)) (node (lf 11142328842320922066958) (lf 1035953267681312868) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750412365) (lf 9150666036628746534988) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 1022435873809694758) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 8926167068) (lf 999895884634652698) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1117004865827602460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176150) (lf 1144039658134208596) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8389566565) (lf 1859806) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 1026919680013271092) (lf 107763145932836) (lf 18143888236557)) (node (lf 13624713411) (lf 7896125293534955274286) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 9372063007504822370404) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195139) (lf 127552744914956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3359055) (lf 990876590349172756) (lf 1335435)) (node (lf 7046766629) (lf 1026938371710943318) (lf 999917878491414608) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 9150620987438333214772) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052578913616040) (lf 138001461231642) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 6493974572352735019030) (lf 81000833945388945089052676)) (node (lf 3288719401) (lf 1135033558861054054) (lf 3288719401) (lf 3288719401)) (node (lf 132506252353743) (lf 9298122896727891165262) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 1022425979412856888) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980732527781374738436) (lf 125353386082332) (lf 107762474844186) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 125351037141020) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 1135024762163773526) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800663) (lf 7674512144379207122956) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214780943) (lf 112155823800327) (lf 990899681972748336) (lf 2214780943)) (node (lf 125907840311491) (lf 1144009971320127534) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 1022405085738827788) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 999881590177972238) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3424599) (lf 7231862348601457147924) (lf 188423)) (node (lf 352291) (lf 125351037190149) (lf 352291) (lf 352291)) (node (lf 8707800064226900869260) (lf 9371873843126332932172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 124807321747488) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 3391869) (lf 999902481436082198) (lf 927820697673220230)) (node (lf 417811) (lf 810743593928343580) (lf 417811) (lf 417811)) (node (lf 1728595) (lf 9298194954321929224270) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 15235252284) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797335) (lf 139647037456412) (lf 999895885037305888) (lf 2214797335)) (node (lf 172627352502298) (lf 126450683035676) (lf 172627352502298) (lf 172627352502298)) (node (lf 190221619183690) (lf 1135030259721961562) (lf 190221619183690) (lf 190221619183690)) (node (lf 136905574121656) (lf 8559982881516640485388) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 6509830169) (lf 1135019264605519877) (lf 114361557975096) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 9371972905825460846638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 1022401787338113038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522847) (lf 6936696425724523053070) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646727) (lf 3408225) (lf 999902481301864468) (lf 1646727)) (node (lf 12684927117) (lf 139646903238746) (lf 12684927117) (lf 12684927117)) (node (lf 114912858300559) (lf 9371909871923351961676) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 124807321780260) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715087) (lf 9060384773) (lf 6789122479731647971354) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 963869282075574300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 125351037190228) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 16845946950) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 1116988374025961518) (lf 122058542678048) (lf 12416458905)) (node (lf 16912982196) (lf 1080990361923141660) (lf 16912982196) (lf 16912982196)) (node (lf 123160269340878) (lf 8486529217773582450784) (lf 123160269340878) (lf 123160269340878)) (node (lf 1139548161054703804) (lf 101164465455116) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 55528894308389) (lf 1135020364855738446) (lf 122058945577028) (lf 55528894308389)) (node (lf 13490512069) (lf 9298077846437966217268) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1022413882368851988) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 101164599672846) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 127552879132686) (lf 548883)) (node (lf 127005338443943) (lf 136348368306260) (lf 1044956072983199812) (lf 127005338443943)) (node (lf 13758980291) (lf 8412724202890844700724) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 124809469149206) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3441003) (lf 14765162516) (lf 11476770955)) (node (lf 105015240155279) (lf 1080989263955099748) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 9372081008709192351820) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 1022418282294476848) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 117656670355484) (lf 990893083426488346) (lf 10403111059)) (node (lf 12819308711) (lf 963883575726948380) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1144040757645852756) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 16846225512) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 1116991672560844852) (lf 103365233573926) (lf 33537051025421)) (node (lf 14161633475) (lf 927837186790375470) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 9372026979807314968678) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 6936642382528994508814) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3490127) (lf 6051252713483388846100) (lf 1597603)) (node (lf 11342766245) (lf 1080981567239487574) (lf 14899871824) (lf 11342766245)) (node (lf 112713566560397) (lf 9372026952319524274228) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 124809334964250) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 3506547) (lf 7674566193072293806102) (lf 13758472331)) (node (lf 11216124826914795094032) (lf 1144040757645852679) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579145) (lf 1035941170838716494) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 1044959920468590648) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83572884127876) (lf 131948911755269) (lf 990910675612794906) (lf 83572884127876)) (node (lf 8120639513) (lf 138546787287068) (lf 8120639513) (lf 8120639513)) (node (lf 136904298930391) (lf 9298185951520720978006) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440164409) (lf 8559955859918876213260) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 157232310468622) (lf 112159112249420) (lf 999913478297354288) (lf 157232310468622)) (node (lf 1026932878448541828) (lf 1008901980485795886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 59930430971941) (lf 1022420478901846028) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293461) (lf 6789095451536813932558) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3211609) (lf 90169885884436) (lf 1237127)) (node (lf 1400971) (lf 126452763508826) (lf 1400971) (lf 1400971)) (node (lf 1695823) (lf 1026932871938080844) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 1022435873407041568) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3506557) (lf 12751912982) (lf 1187857)) (node (lf 1466531) (lf 963865983540641820) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 9372026966613175435342) (lf 6107586579) (lf 6107586579)) (node (lf 1085497268139327664) (lf 127558584090728) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825410069) (lf 927837185984806919) (lf 990893083829141536) (lf 3825410069)) (node (lf 1548349) (lf 139646433181724) (lf 1548349) (lf 1548349)) (node (lf 1558295504352788506) (lf 1135032458745249882) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2072827) (lf 7231844329804901122060) (lf 2072827) (lf 2072827))) (node (node (lf 15033704600) (lf 113258623828046) (lf 127555697705016) (lf 15033704600)) (node (lf 8486466157489704943750) (lf 9298239972726016966702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1022425976594284558) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 990879888481452046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646725) (lf 3514795) (lf 122058542579732) (lf 1646725)) (node (lf 1062952877965000868) (lf 1026943869269082208) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 122609573945487) (lf 1117004865827717196) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177933) (lf 1022435873675477028) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 95666437472284) (lf 7305631313796454940698) (lf 11879456909)) (node (lf 103916265447589) (lf 1035926877187244060) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 138546787336276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 1044959922079203408) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 7674737335355692335136) (lf 1269787)) (node (lf 4094107681) (lf 1117024657037197340) (lf 4094107681) (lf 4094107681)) (node (lf 139652943757518) (lf 9371981940512506298464) (lf 139652943757518) (lf 139652943757518)) (node (lf 2089087) (lf 103363488743436) (lf 2089087) (lf 2089087))) (node (node (lf 11342749859) (lf 117653516222469) (lf 122059750883408) (lf 11342749859)) (node (lf 14027399365) (lf 8265069185507607035956) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 1022431474555158548) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 972881982646845454) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 7969669061156398088212) (lf 1204357)) (node (lf 8486285992611741450374) (lf 139646433132549) (lf 999913479773749318) (lf 8486285992611741450374)) (node (lf 927853687049044106) (lf 9298167918430513791028) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835899561) (lf 1022405086678351898) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3285391) (lf 6493947550754970746902) (lf 13624270987)) (node (lf 105015105872015) (lf 1135032459349426276) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 1080977167783460942) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 1022431476434206768) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161240211) (lf 6040027143) (lf 8560136011600552755226) (lf 14161240211)) (node (lf 12819259543) (lf 1035941170838618140) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769429) (lf 1135043453861691476) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114357) (lf 7674485122781442850828) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537050976269) (lf 1144013269854748677) (lf 14899527718) (lf 33537050976269)) (node (lf 55531042021443) (lf 9371873826633658515502) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764448) (lf 9298276037806919712880) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260681) (lf 8559955861018387841038) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3342673) (lf 7231844334202947633172) (lf 172037)) (node (lf 11879653541) (lf 1117010364392734806) (lf 1818844) (lf 11879653541)) (node (lf 130306960662733) (lf 927853679062138956) (lf 130306960662733) (lf 130306960662733)) (node (lf 811083) (lf 1044959918455324698) (lf 811083) (lf 811083))) (node (node (lf 5301739535) (lf 3408249) (lf 87970996813846) (lf 5301739535)) (node (lf 132503030849705) (lf 1144046255673950320) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 1144027563506221134) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 138001461510204) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 136348502523932) (lf 14899429402) (lf 1237015)) (node (lf 16711622837) (lf 1026938369496236060) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930377) (lf 9150666042126304673878) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466033208) (lf 5903651734897633214476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214830105) (lf 1026932871938015237) (lf 14765391920) (lf 2214830105)) (node (lf 56630151012419) (lf 1116988373153300526) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076773038304280644) (lf 1022435872064864268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375389) (lf 7305604285601620901902) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335889) (lf 3359067) (lf 990888684977258516) (lf 335889)) (node (lf 11879669901) (lf 136347495645189) (lf 11879669901) (lf 11879669901)) (node (lf 43435743043599) (lf 1135019264605585484) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056363) (lf 138003608764448) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3408255) (lf 114359276273686) (lf 5435957263)) (node (lf 29140480991253) (lf 1035923578652311580) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 1008923970718318676) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 1044959921273897028) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 963865986695086126) (lf 7674692299359418548256) (lf 5973155865)) (node (lf 4094074909) (lf 1117015860944044060) (lf 4094074909) (lf 4094074909)) (node (lf 16913268957) (lf 1135033558256894042) (lf 16913268957) (lf 16913268957)) (node (lf 1711436585663037500) (lf 999887087601975308) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1335331) (lf 1008919575289135182) (lf 108864268189756) (lf 1335331)) (node (lf 5973286983) (lf 7600977391653600460852) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 124809469083662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359023) (lf 7305658328797149446158) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384601) (lf 3457381) (lf 990899680093700116) (lf 1384601)) (node (lf 1062952877964951692) (lf 1080987064931844192) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131406606491791) (lf 9298167931624653324364) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941733) (lf 16845668388) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 98965106622492) (lf 999887088541499418) (lf 14027202705)) (node (lf 103915996881045) (lf 1144013269854748700) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 1080987063388209236) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 124809469689944) (lf 1859763) (lf 1859763))) (node (node (lf 745499) (lf 98961684070405) (lf 118757993938976) (lf 745499)) (node (lf 175925887434800) (lf 1144050653250650140) (lf 175925887434800) (lf 175925887434800)) (node (lf 193520556769312) (lf 9298276029010826690656) (lf 193520556769312) (lf 193520556769312)) (node (lf 25636626542) (lf 107761535320076) (lf 25636626542) (lf 25636626542))) (node (node (lf 12148088997) (lf 9060434004) (lf 1818814) (lf 12148088997)) (node (lf 15638077641) (lf 1008905279020630068) (lf 15638077641) (lf 15638077641)) (node (lf 66527500754985) (lf 1044959918052671508) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473723) (lf 7305793436785970806798) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 6936669407425293664276) (lf 1204359)) (node (lf 3825541159) (lf 117656670388310) (lf 118760544075846) (lf 3825541159)) (node (lf 44535388872717) (lf 9150611980239078457396) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 1022413882771505178) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3457393) (lf 7674539171474529533974) (lf 1155085)) (node (lf 8781442908838841073806) (lf 1144039658134208519) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 8265105228598277226574) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 11811971120) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 123154362794012) (lf 120959031001114) (lf 29139004497941)) (node (lf 104465954128022) (lf 1144027563506122780) (lf 104465954128022) (lf 104465954128022)) (node (lf 66526963769417) (lf 1026938369496268886) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020865789331144716) (lf 927853682350473292) (lf 103365904662576) (lf 10478020865789331144716)) (node (lf 55531042086981) (lf 1026916379263664174) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1022395190134030348) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 855766402102116366) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3473749) (lf 999887088138846228) (lf 1220741)) (node (lf 15637815465) (lf 1144031961552699399) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 8486430127586663841868) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 1022408385615937568) (lf 1958125) (lf 1958125))) (node (node (lf 113809185431691) (lf 3506553) (lf 999895884366217238) (lf 113809185431691)) (node (lf 1080961229026295952) (lf 1144052852273938437) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 9150611994532729618510) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 124809335242812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642899) (lf 138547525812252) (lf 90170691190816) (lf 14429642899)) (node (lf 136901614280857) (lf 1135024762163740700) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570648) (lf 9372081014206750490710) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 7674539165976971395084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 794657) (lf 1080976068271767557) (lf 12752191544) (lf 794657)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644037) (lf 15234859020) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359007) (lf 84671925010446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1106053) (lf 3490139) (lf 101165002326036) (lf 1106053)) (node (lf 11879620749) (lf 138547391594586) (lf 11879620749) (lf 11879620749)) (node (lf 12322920481182758518798) (lf 8486466156383682871372) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194661) (lf 1022408385884373028) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3539327) (lf 127553416003606) (lf 3288604689)) (node (lf 33538661720085) (lf 1144009971319816220) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623812) (lf 1117010363385823316) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 1022435875957178438) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 95663551791111) (lf 103364830920736) (lf 14563877015)) (node (lf 8389107765) (lf 1080989262411497500) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862871) (lf 1144046255204073562) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 990883186882166796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013838499) (lf 1080977169192976462) (lf 118759872987196) (lf 12013838499)) (node (lf 7047028805) (lf 8265060178308352278580) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1022401787740766228) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 990888684574605326) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3424615) (lf 999907978860085268) (lf 1138699)) (node (lf 26941189316623) (lf 1144037459580928096) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 9371972922318135263308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 124807321796646) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 112159246352412) (lf 990882088310046746) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 112156226453532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1035953265466703956) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 15235530972) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269898) (lf 98962086723589) (lf 127554087092256) (lf 1269898)) (node (lf 4765294659) (lf 9150395804158429397038) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 9371981942711529554020) (lf 123710025212121) (lf 123710025212121)) (node (lf 140204511707326) (lf 118756651761676) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1368103) (lf 125353251864660) (lf 8560181070686570725444) (lf 1368103)) (node (lf 5302231115) (lf 1135006070466052148) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 1022405086409916438) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375425) (lf 999907978457432078) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 14765113358) (lf 155659)) (node (lf 10847144904496058220550) (lf 131948912214021) (lf 999917877686108228) (lf 10847144904496058220550)) (node (lf 6107521091) (lf 1080962874132348980) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803303) (lf 1022431474689376278) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033385995) (lf 3342697) (lf 118757188632596) (lf 5033385995)) (node (lf 97318524510351) (lf 1080989262411497477) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 9372026965513663807564) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 1044959919260631078) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 5637373959) (lf 8560081968405024210970) (lf 10403094675)) (node (lf 12819308723) (lf 1135019264605519900) (lf 12819308723) (lf 12819308723)) (node (lf 972895731106496662) (lf 1080990361923141716) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566549) (lf 2056414) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477275) (lf 1035926879268028468) (lf 127554355527716) (lf 33537319477275)) (node (lf 14161584323) (lf 9150503890549486485550) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 9372081021903331885156) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 5534689832924518449166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3408207) (lf 999883789603913748) (lf 1597579)) (node (lf 3825606697) (lf 1026938371845161046) (lf 118761215164496) (lf 3825606697)) (node (lf 121510062301387) (lf 9371981916323250487348) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 1022425977399590938) (lf 909421) (lf 909421))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 6789122477532624715798) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 1135033558995271782) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573265) (lf 9371909873022863589454) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372026984762097385646) (lf 1022431476971077688) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840614172431630340) (lf 126450682527749) (lf 990900780007997466) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 126450682986524) (lf 3825639465) (lf 3825639465)) (node (lf 103972048137830297584074776) (lf 1144031961552732246) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 7969660049559096819724) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 963882476215304197) (lf 107763951239216) (lf 1812127759)) (node (lf 918844288368394372) (lf 963865983809404974) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1022407284762116108) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 82472901722126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3473751) (lf 7305649324896429572116) (lf 319495)) (node (lf 352267) (lf 125353251864666) (lf 352267) (lf 352267)) (node (lf 8707854109071898132620) (lf 963882476215369804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 1022424878290599968) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 103364159832086) (lf 7600842263877932630150)) (node (lf 1482931) (lf 918829986595848220) (lf 1482931) (lf 1482931)) (node (lf 5839167571) (lf 9371981930616901648462) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 16845865020) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 96767761055776) (lf 3825410071)) (node (lf 172627352436762) (lf 131948912263196) (lf 172627352436762) (lf 172627352436762)) (node (lf 190221619183642) (lf 1144037459110920282) (lf 190221619183642) (lf 190221619183642)) (node (lf 136905573990584) (lf 84671790792716) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6509830161) (lf 1135019265209892940) (lf 118759604551736) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 9298194936729743179822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 1022405085873045518) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 855771899660337166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187973) (lf 3440993) (lf 8560136008302017871892) (lf 1187973)) (node (lf 15906349221) (lf 139646433181703) (lf 15906349221) (lf 15906349221)) (node (lf 122609573945543) (lf 1026932871938129996) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501005) (lf 1022424878559035428) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 117656670355463) (lf 6936696432321592819738) (lf 11879456911)) (node (lf 103916265447603) (lf 98962086723612) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106488855) (lf 126450683035732) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 1022435876628267088) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1135002771930857477) (lf 12751994912) (lf 14563942553)) (node (lf 17114325167) (lf 1117019159478976540) (lf 17114325167) (lf 17114325167)) (node (lf 139653010940118) (lf 8855464099248444571744) (lf 139653010940118) (lf 139653010940118)) (node (lf 1139548161054572732) (lf 855787292689137676) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10773132748219717271556) (lf 1144027563976278094) (lf 13154893892) (lf 10773132748219717271556)) (node (lf 14027399367) (lf 9371864822732938641460) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 1022418280415428628) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 999902480899211278) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 5682272796012252938260) (lf 548899)) (node (lf 11745419427) (lf 138546787287045) (lf 14765555780) (lf 11745419427)) (node (lf 13758980235) (lf 8486511179185817124916) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 1044959918186889238) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3457387) (lf 14899380244) (lf 13624254603)) (node (lf 131404458762415) (lf 1117018059967332357) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412305) (lf 963883575726997582) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735087) (lf 1022420481317765168) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 117656804573212) (lf 101165404979226) (lf 12013723795)) (node (lf 12819308695) (lf 113255738097692) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348821) (lf 1117024657037197396) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 5682236762817187397644) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 1135006070465789957) (lf 107763280150566) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 8412643134799017001006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 9298276032309361573990) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 7231790287708884205582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 6789122476433113088020) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1080981567373705302) (lf 1044956074325377112) (lf 11879653543)) (node (lf 121509793849485) (lf 9298276004821570879540) (lf 121509793849485) (lf 121509793849485)) (node (lf 909411) (lf 138003474497562) (lf 909411) (lf 909411))) (node (node (lf 13758505101) (lf 3539315) (lf 7969714098252183502870) (lf 13758505101)) (node (lf 11879702697) (lf 1144040758250029158) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353741) (lf 1080977167783510094) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 12348842040) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 131950321729564) (lf 118757591285786) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 139646433132572) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 9371972927815693402198) (lf 123709622509721) (lf 123709622509721)) (node (lf 66527500640313) (lf 81373255860236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 157232310435854) (lf 112156226453511) (lf 114361021104176) (lf 157232310435854)) (node (lf 1026932878649892996) (lf 1026916379263713326) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 124807321583628) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 6936669404126758780942) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3227993) (lf 6789149498030877360148) (lf 1368199)) (node (lf 11745452195) (lf 126452897726554) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139655) (lf 1035940071327039564) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859787) (lf 124809335013408) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3539325) (lf 107762206408726) (lf 1140973581)) (node (lf 1466515) (lf 95663551791132) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 9298276019115222040654) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 1859774) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 95663149137925) (lf 999900283083882528) (lf 5972893717)) (node (lf 499765) (lf 1026943867054456860) (lf 499765) (lf 499765)) (node (lf 139103322218701) (lf 1144039658134208602) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089211) (lf 7674566187574735667212) (lf 2089211) (lf 2089211))) (node (node (lf 15033704592) (lf 963883579015348302) (lf 12752224316) (lf 15033704592)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 65427989127207) (lf 1022431474152505358) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162407) (lf 999887087736193038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253521) (lf 3375461) (lf 12751896596) (lf 1253521)) (node (lf 1062946280492531852) (lf 1026943867054456839) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131405666967695) (lf 1135019264605634636) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974509) (lf 124809335046180) (lf 1974509) (lf 1974509))) (node (node (lf 14026940557) (lf 95666571690012) (lf 7674566195271317061658) (lf 14026940557)) (node (lf 103916265447573) (lf 1080962874132037660) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 139646433181780) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 15235416144) (lf 2056403) (lf 2056403))) (node (node (lf 237595) (lf 1144009971924451374) (lf 990906277968871456) (lf 237595)) (node (lf 4094042145) (lf 1135039055815114780) (lf 4094042145) (lf 4094042145)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 210015244697710) (lf 120959030886412) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12148056227) (lf 117656670355540) (lf 122060287754328) (lf 12148056227)) (node (lf 14564270277) (lf 9371873829932193398836) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 1022435872601735188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 120959030902798) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 82473304375316) (lf 1335429)) (node (lf 1384489) (lf 139646903238740) (lf 8560226107782356140102) (lf 1384489)) (node (lf 1679437) (lf 9371954894725486215220) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1130491477735243802) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3375473) (lf 6789095455934860443670) (lf 11476885643)) (node (lf 131404458746023) (lf 1135032459483644004) (lf 131404458746023) (lf 131404458746023)) (node (lf 101553310987325458780586000) (lf 1117005965339295822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194319) (lf 1022435874480783408) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 9060433948) (lf 103364428267546) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 1080977167783411740) (lf 12013854871) (lf 12013854871)) (node (lf 53332287332377) (lf 1144050653250650196) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549861) (lf 990869992742436876) (lf 16980549861) (lf 16980549861))) (node (node (lf 10477894764999764770828) (lf 1144013270325116980) (lf 127554489745446) (lf 10477894764999764770828)) (node (lf 46734412161093) (lf 963865983540953134) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714698912) (lf 9372063014101892137072) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 81373390077966) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3375445) (lf 7674566191972782178324) (lf 303109)) (node (lf 12416524453) (lf 1135024762163740677) (lf 15571058792) (lf 12416524453)) (node (lf 121510062301325) (lf 7896134317226884448332) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 15234973722) (lf 811051) (lf 811051))) (node (node (lf 43433863536651) (lf 3424633) (lf 7305658333195195957270) (lf 43433863536651)) (node (lf 132503030849681) (lf 1135043453861691397) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353681) (lf 8412724217184495861838) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 1130512370738184252) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777027746147745798) (lf 138546786828293) (lf 127553684439066) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 1035945568885194780) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 9298239994716249522262) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543862660726840) (lf 6493947545257412608012) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214830097) (lf 1026932874152804428) (lf 14899609648) (lf 2214830097)) (node (lf 56630687948871) (lf 1135002771931217966) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 124809334849548) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440925) (lf 7674539167076483022862) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598033) (lf 3391835) (lf 96766955749396) (lf 598033)) (node (lf 12684976293) (lf 136348368306266) (lf 12684976293) (lf 12684976293)) (node (lf 12322920481182758551622) (lf 1144026463994544204) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1663147) (lf 1044959918857977888) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3441023) (lf 122060555862038) (lf 2214731789)) (node (lf 33538930286629) (lf 1080959575597105180) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 1026938369496236116) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 15235317828) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 963865986829303854) (lf 990895282852429856) (lf 10268893333)) (node (lf 8389107765) (lf 1135030259721961500) (lf 8389107765) (lf 8389107765)) (node (lf 16913244364) (lf 1144040757645852762) (lf 16913244364) (lf 16913244364)) (node (lf 208915598835772) (lf 8560009903114404757516) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 2617548835) (lf 1026933971449659397) (lf 990906279847919676) (lf 2617548835)) (node (lf 7047028807) (lf 918833285667848244) (lf 7047028807) (lf 7047028807)) (node (lf 108203214755541699262988326) (lf 1044959917650018318) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408175) (lf 990883187016384526) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646745) (lf 3506533) (lf 8560172037099036901396) (lf 1646745)) (node (lf 1433647) (lf 1117015861816655968) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 9371954907919625748556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484301) (lf 1022413883576811558) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 112155286536197) (lf 8560009910810986151962) (lf 7674638256168252850316)) (node (lf 134702859460773) (lf 927853678659469340) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610110881943) (lf 1117015860944044116) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 1044959922616074328) (lf 1728691) (lf 1728691))) (node (node (lf 10403070090) (lf 98964972666932) (lf 122060555943968) (lf 10403070090)) (node (lf 175925887434784) (lf 1144052852273938460) (lf 175925887434784) (lf 175925887434784)) (node (lf 193520556703776) (lf 9372081019704308629600) (lf 193520556703776) (lf 193520556703776)) (node (lf 210015244697710) (lf 990900779068473356) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 15369314469) (lf 123154228576340) (lf 15570813032) (lf 15369314469)) (node (lf 15638143177) (lf 1026919677798547508) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 15234924564) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 999906878945787918) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 855768601528057876) (lf 1335431)) (node (lf 7046766631) (lf 1008923973201428566) (lf 14899789894) (lf 7046766631)) (node (lf 59928820162573) (lf 9298185932829023305780) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 1022418280818081818) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42333143932939) (lf 3482023) (lf 990876590483390486) (lf 42333143932939)) (node (lf 8781505959783715651726) (lf 1144039658738401380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573325) (lf 8412679181188222074958) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911023) (lf 15235153968) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 125351036682245) (lf 122058542628890) (lf 46731190542357)) (node (lf 101167016493206) (lf 117653516222492) (lf 101167016493206) (lf 101167016493206)) (node (lf 103972048137830297584173128) (lf 1035945568885227606) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8121147495) (lf 6936642381429482881036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020867438799912972) (lf 927853682484691020) (lf 12752126000) (lf 10478020867438799912972)) (node (lf 97926090784102505085681668) (lf 1080959575597416494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 1022398488668962828) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 7231799294908138962958) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3490133) (lf 8560009907512451268628) (lf 1351813)) (node (lf 15637881001) (lf 1144031962157006934) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 8855365009061525962828) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 1022413883174158368) (lf 1941731) (lf 1941731))) (node (node (lf 113811198713999) (lf 3187075) (lf 96767089967126) (lf 113811198713999)) (node (lf 1466419) (lf 1144052852743716988) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 9298185947122674466894) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 138003474776124) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963853893275631750) (lf 139646432673797) (lf 6789149504627947126816) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 1144031961552699420) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 1026943867054456922) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 7969687071156861091852) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214830105) (lf 1080976069681348684) (lf 7969876246530466807864) (lf 2214830105)) (node (lf 127008023060679) (lf 9298167915131978907694) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 16845471756) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408159) (lf 6051252710184853962766) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187975) (lf 3539291) (lf 855787293226008596) (lf 1187975)) (node (lf 12685025421) (lf 138546787336199) (lf 12685025421) (lf 12685025421)) (node (lf 12322920480632667160590) (lf 8855401037858544992332) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389533805) (lf 1022413883442593828) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 9059926021) (lf 6051252716781923729434) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 918833285130780700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623764) (lf 1135024762163740756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 124809469542470) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 1026916381478387758) (lf 882809991307231264) (lf 10805780629)) (node (lf 8389107741) (lf 1117018059967332380) (lf 8389107741) (lf 8389107741)) (node (lf 140202833862863) (lf 1135043453861691482) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664395965) (lf 990888684440387596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8338730055520019054755) (lf 1117005966212005966) (lf 14765490236) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 8412634130898297126964) (lf 5973352521) (lf 5973352521)) (node (lf 1071984270166999238) (lf 1022405086275698708) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3309873) (lf 999895883829346318) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006739467) (lf 3457383) (lf 990906277163565076) (lf 1006739467)) (node (lf 25841409253391) (lf 1144037459110920199) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 9150621000632472748108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 1022424878693253158) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 113254932381701) (lf 990883187821690906) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 1008918473160097820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1080989262411497556) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 1859804) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403070090) (lf 98964972716084) (lf 96768029491236) (lf 10403070090)) (node (lf 5033730115) (lf 9371756733043346669614) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 9298240002412830916708) (lf 123710025212113) (lf 123710025212113)) (node (lf 140204511576254) (lf 122060555780108) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 56628003282983) (lf 125353386082388) (lf 108864805060676) (lf 56628003282983)) (node (lf 5167996995) (lf 1144013269855010868) (lf 5167996995) (lf 5167996995)) (node (lf 108807751456828358694338600) (lf 1022407285433204758) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 114358739402766) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548875) (lf 3178821) (lf 1044957168870948878) (lf 548875)) (node (lf 10847144907794660253702) (lf 131950321729620) (lf 118760409858116) (lf 10847144907794660253702)) (node (lf 6107521035) (lf 1116991671688183860) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404873) (lf 1022435872735952918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3359083) (lf 122060555845652) (lf 9597722763)) (node (lf 105015240155303) (lf 1080989263820882020) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412361) (lf 9298276018015710412876) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 15235072038) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 9060384796) (lf 96767358402586) (lf 12013707411)) (node (lf 12416606375) (lf 1144026463994478620) (lf 12416606375) (lf 12416606375)) (node (lf 999917878962077846) (lf 1117019159478976596) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8389566517) (lf 15570108515) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 1080962875541815348) (lf 96768163708966) (lf 15944730714125)) (node (lf 13624729795) (lf 927837186387722286) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 9150666050922397696102) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 5682263785514463297550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3440975) (lf 8559982885914686996500) (lf 1335443)) (node (lf 7046832169) (lf 1035945570965700694) (lf 122060556337232) (lf 7046832169)) (node (lf 114912724082829) (lf 9150666023434607001652) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 1022431474957811738) (lf 893027) (lf 893027))) (node (node (lf 9887797112474035109892) (lf 3424627) (lf 855771900197208086) (lf 9887797112474035109892)) (node (lf 7583703081) (lf 1144040757645852677) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595473) (lf 1008919572671840334) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 1022435875017654328) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371656237060) (lf 126452763508764) (lf 990906277566218266) (lf 83418980840616371656237060)) (node (lf 8120639541) (lf 131948912214044) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297449857048) (lf 8486529212276024311894) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2039929) (lf 990873291277369356) (lf 2039929) (lf 2039929))) (node (node (lf 1288047087359016974) (lf 963882479369502796) (lf 999907980739133488) (lf 1288047087359016974)) (node (lf 8412634141899923931268) (lf 9298122879135705120814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1022413881831981068) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 5903651735997144842254) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3490135) (lf 990882087907393556) (lf 581639)) (node (lf 1433771) (lf 125353386082394) (lf 1433771) (lf 1433771)) (node (lf 8707854107422429315212) (lf 112156226519116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 1022425977802244128) (lf 2056431) (lf 2056431))) (node (node (lf 927837190414786694) (lf 3441021) (lf 120959030968342) (lf 927837190414786694)) (node (lf 12148170915) (lf 927837185984806940) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 9150666037728258162766) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 124808529952848) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 6936804522011184791584) (lf 5972893719)) (node (lf 1414163271698956314) (lf 136347495645212) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 190221619118106) (lf 1035953265466703962) (lf 190221619118106) (lf 190221619118106)) (node (lf 1121530463204868280) (lf 6936696424625011425292) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805772432) (lf 1144026464464650316) (lf 14765457464) (lf 10805772432)) (node (lf 8486466154191170060422) (lf 9371981913024715604014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 1022408384407977998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 7231844330904412749838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3473761) (lf 103364025614356) (lf 1253509)) (node (lf 15906349197) (lf 139647037456474) (lf 15906349197) (lf 15906349197)) (node (lf 114912858267791) (lf 1035940071327088716) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 1130512369127571492) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 138547525812229) (lf 855771900465643546) (lf 14026940559)) (node (lf 101716973740181) (lf 1008905279020367900) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788998) (lf 131948912263252) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007251) (lf 124809335406672) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1135002772535476270) (lf 990899680899006496) (lf 14564139161)) (node (lf 17047216302) (lf 1135033558256893980) (lf 17047216302) (lf 17047216302)) (node (lf 139653010940110) (lf 9371972933313251541088) (lf 139653010940110) (lf 139653010940110)) (node (lf 1139548160517701820) (lf 990895281510252556) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10773348921001831055364) (lf 1144027563506122759) (lf 122059079794758) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 7896134304032744914996) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 1022420479438716948) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506485) (lf 103363622961166) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 5903633724897170210836) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 138547391594580) (lf 14899773508) (lf 15503515811)) (node (lf 13893198019) (lf 8855446060660679245876) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388489) (lf 15234940950) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 3506539) (lf 127553281785876) (lf 10403045515)) (node (lf 131403519221903) (lf 1117018060839911524) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 113255738146894) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 1022424879364341808) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 6040027141) (lf 7674692296060883664922) (lf 14161207443)) (node (lf 12416508055) (lf 1008919572671741980) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882133) (lf 1135039055815114836) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 5903597691702104670220) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477269) (lf 1135006071070359604) (lf 999907980068044838) (lf 33537319477269)) (node (lf 1613893) (lf 8855364992568851546158) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 9372063008604333998182) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211529) (lf 990873291411587086) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3244369) (lf 6936696429023057936404) (lf 1089541)) (node (lf 12416524455) (lf 1117010363385823237) (lf 14765719640) (lf 12416524455)) (node (lf 121510062301381) (lf 9372062981116543303732) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 124809469181978) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 3252619) (lf 990879889018322966) (lf 918813498284261508)) (node (lf 11879702673) (lf 1135039055815114757) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 1117005965339344974) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 15235219512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98966046916740) (lf 136347495137285) (lf 122060555894810) (lf 98966046916740)) (node (lf 12416622761) (lf 117653784674332) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043081) (lf 9150621006130030886998) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 5903633720499123699724) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 157231907782670) (lf 112159246467148) (lf 118759067680816) (lf 157231907782670)) (node (lf 1630279) (lf 1035923578652672046) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 1022425976460066828) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277079) (lf 855768601125404686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3277145) (lf 990883187419037716) (lf 1630343)) (node (lf 11745452171) (lf 131950321729626) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139599) (lf 1080976068271833164) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859755) (lf 138003474546720) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3359103) (lf 999907978994302998) (lf 2214731791)) (node (lf 1482805) (lf 1008901980485435420) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9372081009808703979598) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 2056382) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 95666437783598) (lf 101165807632416) (lf 3825475609)) (node (lf 499741) (lf 1035951066443415580) (lf 499741) (lf 499741)) (node (lf 138553499295948) (lf 1080990361923141722) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 7969714092754625363980) (lf 2072701) (lf 2072701))) (node (node (lf 123156108083344) (lf 113258623877198) (lf 990899682778054716) (lf 123156108083344)) (node (lf 4899528773) (lf 9298276001523035996206) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 1022435872199081998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 87970459942926) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384593) (lf 3391845) (lf 7305793440084505690132) (lf 1384593)) (node (lf 1062952877965000844) (lf 1026943869403299936) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 122609439694991) (lf 1144026463994593356) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484325) (lf 1044959919126413348) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 98959536390149) (lf 7969714100451206758426) (lf 11879587985)) (node (lf 101716973625493) (lf 1116991671687872540) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1026943867054456916) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 16846028880) (lf 2056371) (lf 2056371))) (node (node (lf 6107144219) (lf 918833288956182580) (lf 999913477223612448) (lf 6107144219)) (node (lf 3825606689) (lf 1144046255204073500) (lf 3825606689) (lf 3825606689)) (node (lf 53332287299617) (lf 9298240000213807661152) (lf 53332287299617) (lf 53332287299617)) (node (lf 210015244697710) (lf 12751831052) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 15369281699) (lf 6040485893) (lf 14497071192) (lf 15369281699)) (node (lf 15638012101) (lf 963869282075836468) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 124809334915092) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 122058542530574) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 5903651739295679725588) (lf 1597573)) (node (lf 2751782949) (lf 139646433132551) (lf 114362497499206) (lf 2751782949)) (node (lf 44535388921925) (lf 8486529193584326639668) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803241) (lf 1022407285701640218) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 3408241) (lf 855768601662275606) (lf 13624369291)) (node (lf 131404458745999) (lf 1144039658134208517) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901283135817486237712) (lf 1135020364117213262) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194287) (lf 124809469362224) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 123151744991237) (lf 882809990904578074) (lf 1220629)) (node (lf 12819161239) (lf 1117005965339246620) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865737) (lf 1144052852273938516) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549813) (lf 5682263784414951669772) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478020867438799962132) (lf 1144013269854748679) (lf 990893084902883376) (lf 10478020867438799962132)) (node (lf 55530505183301) (lf 95663552102446) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976446263456) (lf 9372081028500401651824) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 6493929531958414721038) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3391829) (lf 7969714097152671875092) (lf 565253)) (node (lf 15637749925) (lf 1135024762768031830) (lf 15571075176) (lf 15637749925)) (node (lf 130306155323533) (lf 927853679464792140) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 16845586458) (lf 614443) (lf 614443))) (node (node (lf 5301985295) (lf 3449251) (lf 990883187553255446) (lf 5301985295)) (node (lf 16174686377) (lf 1135043454465704056) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 8855446074954330406990) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074417) (lf 1022431477239513148) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118207768879251) (lf 138547391594524) (lf 6936714450018637217824) (lf 118207768879251)) (node (lf 16711622809) (lf 1080981565829988380) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570696) (lf 9372026971011221946454) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496542763149099064) (lf 6936669403027247153164) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 270365) (lf 1035940073407561804) (lf 127555160834096) (lf 270365)) (node (lf 98530627489893313900199942) (lf 1144009971320176686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678058756990325784612) (lf 124809469067276) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490077) (lf 990876589946519566) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598041) (lf 3440987) (lf 6936804515414115024916) (lf 598041)) (node (lf 12684976269) (lf 136347495645191) (lf 12684976269) (lf 12684976269)) (node (lf 100949364581849158054887438) (lf 963882476483821644) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9224444023323630321834) (lf 15235022880) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3473791) (lf 14765178902) (lf 3288473613)) (node (lf 33538930286613) (lf 1116988373152940060) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 1035945568885194836) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 16845930564) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 95663551791109) (lf 999902482107170848) (lf 10805780631)) (node (lf 8389107741) (lf 1144037459110920220) (lf 8389107741) (lf 8389107741)) (node (lf 138553499295948) (lf 1117024657037197402) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598770236) (lf 87970325725196) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 3422855203) (lf 1026933973664432206) (lf 114361826410556) (lf 3422855203)) (node (lf 5436416069) (lf 7896125296833490157620) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 15234875406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 999890386271125518) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646761) (lf 3359079) (lf 107762072190996) (lf 1646761)) (node (lf 26941189349415) (lf 1135030260326170720) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 8486529206778466173004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072813) (lf 1022418281623388198) (lf 2072813) (lf 2072813))) (node (node (lf 1204243) (lf 112159112134684) (lf 87971265249306) (lf 1204243)) (node (lf 134702859460757) (lf 112155823800348) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 1135030259721961556) (lf 119311441649815) (lf 119311441649815)) (node (lf 1126034062429536434) (lf 15235481688) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10403070090) (lf 98961684070407) (lf 14765260832) (lf 10403070090)) (node (lf 175925887369248) (lf 810743596478529582) (lf 175925887369248) (lf 175925887369248)) (node (lf 1585320401054597152) (lf 9150621013826612281444) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140203773386943) (lf 108861046964236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15369412773) (lf 123154362794068) (lf 7674737355146901635140) (lf 15369412773)) (node (lf 8560262142083443769540) (lf 1080962874132299828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 16845537300) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522875) (lf 107761669537806) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 7674539170375017906196) (lf 1597575)) (node (lf 3288670245) (lf 1008923973335646294) (lf 127556637229126) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 9371972909123995729972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150634525732254580904) (lf 1022420479841370138) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42333143965709) (lf 3506545) (lf 999883789738131478) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 1080990363332509798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595533) (lf 8486466157483194499150) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718415) (lf 16845766704) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801187861) (lf 125353251864604) (lf 12751945754) (lf 46732801187861)) (node (lf 104465954029718) (lf 6040485916) (lf 104465954029718) (lf 104465954029718)) (node (lf 103971162662587912732344344) (lf 1080981565830021206) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147479) (lf 855765302456254476) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813719) (lf 112155823800325) (lf 7305793455477668479024) (lf 2214813719)) (node (lf 97926681079912863791333380) (lf 1116988373153251374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 1022399588180606988) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 7305586271203111387150) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3539285) (lf 87970862596116) (lf 1613957)) (node (lf 1400875) (lf 123154228576346) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 9150512914241415659596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 1022418281220735008) (lf 2056429) (lf 2056429))) (node (node (lf 113811198697611) (lf 3219847) (lf 999900282412793878) (lf 113811198697611)) (node (lf 434227) (lf 1144052852273938439) (lf 434227) (lf 434227)) (node (lf 8855446076609906933904) (lf 9371972923417646891086) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 1044959920737026108) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 139646903238684) (lf 91270202834976) (lf 1253401)) (node (lf 4093992987) (lf 123151745499164) (lf 4093992987) (lf 4093992987)) (node (lf 9150593986187843141784) (lf 1080987063388209242) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 990876589812301836) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214830097) (lf 1117004865827602437) (lf 107764488110136) (lf 2214830097)) (node (lf 118211393151171) (lf 9150611976940543574062) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474179749) (lf 1022398488803180558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473695) (lf 6493974567954688507918) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1253511) (lf 3318163) (lf 7674692292762348781588) (lf 1253511)) (node (lf 15906349233) (lf 138547525812314) (lf 15906349233) (lf 15906349233)) (node (lf 114912858300615) (lf 9150548943038434689100) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194637) (lf 1022418281489170468) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 98964972404743) (lf 6125039693076896153626) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 927840484519739420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 1144031961552699476) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 1044959921408114758) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1035923580733145134) (lf 972881983854805024) (lf 12416393365)) (node (lf 68723570810909) (lf 1135032458745249820) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579599) (lf 1144050653250650202) (lf 140202699579599) (lf 140202699579599)) (node (lf 139104127525053) (lf 96766418878476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 1135020364117164037) (lf 14899707964) (lf 1351717)) (node (lf 7047094345) (lf 8855355988668131672116) (lf 7047094345) (lf 7047094345)) (node (lf 1071984270166999206) (lf 1022407285298987028) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375413) (lf 96766553096206) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1812045835) (lf 3506535) (lf 999913476418306068) (lf 1812045835)) (node (lf 11142328842871013457958) (lf 1144037459715145824) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8781650092016033906830) (lf 9298194953222417596492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523751535) (lf 1022425978204897318) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570207763) (lf 113258757996572) (lf 8560036932408750424090) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 1026932871938015260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1117018059967332436) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 2056412) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403070090) (lf 98962086723591) (lf 101166076067876) (lf 10403070090)) (node (lf 5570650179) (lf 7600977388355065577518) (lf 5570650179) (lf 5570650179)) (node (lf 123710025212065) (lf 9372026978707803340900) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555359906676926) (lf 14765096972) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628003266595) (lf 126450682986501) (lf 999913479639531588) (lf 56628003266595)) (node (lf 6107537483) (lf 8265105214304626065460) (lf 6107537483) (lf 6107537483)) (node (lf 108807751488355205353373736) (lf 1022408384944848918) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440961) (lf 990910674807488526) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p39083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e6c3c849fd882a4e7c72c80ef02c627f403c539f87ba05442b78527273b126c426939b915e20ba9ccc2b900f14e5e6de8eef0e9a19442218ed7083631dc63d938d264522067778651007e00e42218ed71b7a106c4da47c78c8e1b8c35387270d861b043a0823901e60fc40b38f0b04ba09646de8e730062088c9cb85ff110222fc3e381e703aa3a241858ecea72f0f541ed8ee31dae013c01f8078a72b194c32392b300f2012414f47c9915e1f229c9ca99153a01e29c8c6eb0c8e1b8c30686c304b2170a9c7c0e700f14e3691d8372a717235c43e9350a713059c03c417b9a962d7c0b88e3702f305ec0108178a70f127c2b0538585621a5c14e5383a4821c143148750a7030d142a5d37d0a954dfe10f81e4a6fb1fdc402885ca6f71d3434c877aa4fb15d4429d27d10a54de612181e4a6ef06ec2ba5375916e210a9afd35f0cee30b29b9c86b10554dc60b3823901e601e294bc171252d4dbe40287f6a6bf19e45f0935f118223444298c0726db0ffc9ad487d913a21f29b5c8cf0fda4da63b793678db20d029b2c8630ae54d8e94088c0a6c305cc91e83430c6e4a529afc6590ea21c0c3398c1aa6bb13242a1535b82e6151a3c5c85303761e2c4308574a6b3072c72b5357918a218a411c8d110454b862cf92e0a6ab084414d535381ca030a9a8c3b50ba14d3e0e59176a69b1794358534b84720cf29a4c4ff06414c7e24f8478a5d70fbc03c48898f260162412c889118a209229dcc07263e23043c5885325d614ea9a3c5d90c3d4d1633586c0a6874b6c3b653418cfe1db299fc88d0c714cf63498778a6771c8c3b847858f0a230a99cc4850d654b6e46788d30f161e14460885525b618a43ab52e987fe19949745337a612195a99ac7fb06ed4cce4688852a5fb151c2a2862f25f94cc6038807503914cbe1e081cca65b1a2c3b952d7839645e2434c8c3118a1ff23c3c78710d114ee96b85448a6f14dc03a853aa6574b2c3e953298822103c01653278ea24c963ed93238e421a143b745d78b3e175a990c5a30d360f042f0531f8eaa1c145fc531d86ca1dea98dc2310456170a98cc5a30b4e084a443c78b110e18e298bc6391182234444353158cda4ad413582b10425216e3c3885aa6271994988d30f0ea249d6460878b10a6233c93a530f88061a2c36686d10eda4c3625e8542a617231442a5309881a102c01653078eda12f625e8854a60b00a40bb5303812e0e2c089802ca60317942e952ffa5ca235297ec6d70ed94bee2d285a700594be6391876ca5ef232440fc89d103d4bd62a686750ecd4bce35892f19186231444b52efa4722252976c7d311a22252975c16f15dd4ba6469878510aa233c3c588c10ea21b442a152e78b421c5433785c28fb74b2c46747898f121f6a972c8b710f54b8e120827ea5c30ed42eb52df82e643ca422c87d113a2112963c775258e09fa96ec63910b2227444652db8a861b443aa42798c5618dc359827908b14b6626284e6a5af131c5fc442188424b5642988d110354b4e0b3833ca5a30904152827ea59f1324201854aa59b214c965c8d111811f6644e87d8a59309041418775258f1f6444e88d6a58b0324063802100da04f23c9c8930f254b0e16686f7021e0c6a960c38107890c0e01e822b03b207e217cc2f90dd20c0a084c0ef03a1041e08481070ded4afe162831aa57b00ec3898130a577161436352b989da1bda8b5c3d307ba45aa95bc03b02be01e22edc5a30bb6195a95ac22d045609aa959c04d045e01e2094c10502be04a2958c163038d4abe02783e900f14ab68bd86ad22e14aae2d192a98e9a1bda953c0af0cf209aa952c0e9038d4a8e45f87c68007058c0e74001800e000c0008059076e1e34409c8bd10254a863f788c50f794a7e94d85470686214c369929d8f1623043ac529b8fda1fd43c587871182216c2a285470da218a43ac5299816e06aa94bc347252b1b7c2a4529381d602ba948c74b0cde1c543b1528f87e601e2946c8c10f161fb445183410c6a1b82313c6270c561b841a0928b914e22dc3f85289820604ba943c06d0a714a1641086390f0e223a941c6a308fd4a0646887eca4ff491c2b8527d91a2218225ec78511a512de25b8071097949ee2418574a4d7233c469878b0f0a23043f787550da649aa93cc68d04821dcc9308344a4ef16842e052758d16100c3b686d70a8549ce46d837724e31e24401526f87da1d02928c1730691491e91c88609843491c6c38d8b184249446c4926d8e1e499e3a586770ec549469289266a4d71d5c934c62b068130866c5834b18423624933d26516c5494e1a186d324a549960b6925da4ba1e2c46087550d9a1b4c3b8926386864986469925f918a1fba92ec7ed119e0d0c36c8770984330843f787f50f0a1e1c469885b0ee21dcc36b862f16c605b42a58d4ea4af0afc1a04c21a4ae308292dc1bb064e0dd2610c34b06860afc1b08c20a4b30e6c8e7525782da2d8a92ac4830ae1491e6c5871b248e1dc2929c3450c561d4a928c35716c5493e1f78620a49b214c42a878b0f0a2304469924b8ea24926312876ca48f233c3c588611a0a2d8c28981b90ae5491637d86650ea5490e38083270e6549062638542a47f0e041f18711075148f60b98344a4771fec91cc8d1119d186e3c388d8839b168c34e82110bc1072e0e5806d0399186630c80770c35) (ReplayFast.packedGroup 6 0xffc9208991a5aa107a467c52b0e81210e4678a770d1627343488aa30e421dd446a88b710861d0429589911b7927364678a770d161b0424084ad138a0fec4e68455104e22dc42187411b7b142c2958a37141e1c8c96c49cd875e1d042ee852b154626461da8a36919f15b42258039007a1d0c191932d119e23443fd89910d821b2c32582a104e20d2c1b9499180ca01ac3ac84b892ab00ec01e9049208a173c82048698b4221a243dc87b116e209a3acc49f0ed61d62434c7110c1a17023acca7700ce01940e785670ca706ec8bc4527838224da0bdc65310d2149c01e803902f6264401c803f0ca2110c4aa89c482f7149c01c803f10d218142f1817b0e9a19443308703139a110c3ac8955264e26da3acc7030cc216744e38a1506a20e6c3ac8ef90b6527362938039007a21a432989918d7e09b2439c89d10e525567778ed7083636f2426c74d05160d9a3c8c6850ba11bbe457879100b1126624c8561a7360162293c5610dc64eb443486170c8e2554363817b132227349d986050bc616a437786a71dde3964293873f109a01e4298815b02c237dc7678ee307a24edc0198e1100863ac40a78eef01ba191c36382b11bb2074c9dc8e7304420b641bcc05906f207929dcc6ef06060c729dbc7030cc2167417f82fd03be0d2c2da92938ea63be643888b7118d3b3e1e3802b0562376637782130639213615a874d06ce3b3a293ceef0dc64ecc72c80dd0e4e1d1477c83dd02a215bc24c882f115e2134293852509c637641e3802907023b5c26c8df702be04aa6ecc4e30e9a19443238ee309ca3844782815900f2039423c856a8ac31b8c9d688690c2e191c4aa86c7139a4ecc30286a70e4e112c7778e5901ba15843a28ef902a215bc94983c91bb2039474452939dde3be41ee844b0dda138c292884d115e20bc24d92931bb21414072815900f14a4e20a83c52582009476b841b252636f22b0c5610a6201e40728dd909e63c122b0c44b0e9a0f246ec80e500f23c1429a8560a76b0a1c10953b39cf227643a253a190921eb645e87aca72b090496e4a958a6a01e24ecc1631529273632386510092013c23c89d90e7e4e546ec89cc914b231445286e09bb33bbc77184511bb12736376804b009e14144e68ef909ca3b8a9cac04b1c21255643493ad272a1b8c9d087450d7e185c4aa8e89866e01e24aacef91d3e1bb4329864700960124026804f1c223764744829b1dc6141413d84e512a94ec69d48123275f212c3d2c8bf0f494e5625a9394a7530f6429353a38f321e3a9d0c6bf0e7e4e840788f0b9d623c2c74f53a18e7e1afc30b8eb11d3e276403c81651e170dbc72c49d9809a012c377831c932321a430b93ad0e9a1bbc32386e31e161b1c4c8874511024e449ca80790a6227649d0539589624e829c8c53513fb12d403c499190d21cfc3238f0b0d8e181430b817b0b524eb43298337132203b413789fd04d9264639f859d0e9a1bb403c92af0096297c5608aa50a0a1a143908a3909920ccc3ba899111aa0afc9c5c70b270f22dc453c8a70dc127f63a686ed05d607e4015801d00f212d42538ecf078a0c3428289fc8fc323143f04f0b90d205ec9d686e3270e1d1419b86170c0a1b8c3a2938b0d7e178c2ce86ed0ca2191c9c882b5272a01e4957828b00962a9428284790d0a1c847858a38a723185c30286e30e8a4e2c19986bf0bc6167437686510c8e0ae403c92af0096012455289691322141423c86850e4209041a682bf1472278c1a0935110fa1fca9c5c74d15820cdc9cc5387a74633ea422c72509ce21142e84f0b8eea4e2c4f14ec1905a1e6645f87989d6b0d9c18c4e7982ca2a5607780789103012c026831c90d305ec9d686eb0c8e1b8c36186c10e864e1c11c80f310d22a5403c92b3009e177c4408aa4952b00f401f8f0b1ce616b476b486985421c0c33086e30e860c8c1a8837310d21d4a440cf0b1d12173c771417ba75a1bac32386e302f64e44440860d0d861b042e087430b8608e4079803f00f24acc9d486470dd6177c0278aa5152a0d340fb8990952b3b0473c85cf1d6922069d6864711022a5411c86170d854eb632386e30c2a1b049d3c3f10e812a569c8817b0ca6191c9d386c727522a4c54a807901da09ba9d5c0f100f14e9e0bd93a727530d4476253a7a7222a4c54a939891034e440bd86e30e86185c30a8ec51d620dac1b48e591d3e1afc44053a5924601e29c8c17b0dc64e1c76293910e8a3ac40b2836b1cb14e46306833b06a20d3460e53878dc61d040b3874293b34e1c78248818ca2191c3638eef110203bc03c92af00923b8c23c8dd908a227620bdc6e302f61d0c30a874527224e942958cfaa74b14e49d1ceff0af63c129c8c6e302f64e443a253a18a9e3bfa9c8c53519f7154c77f49fd8ac23c123e3c05903ce0de6951878e82f71f1c30a939102f60de474f86bf11020ae412c8e73042e3a2419b92b286f3086410f8e891ce60bac181417b8f8e1cfc3028615272205ec1bc86470d8e3be467d8eff13fa37dc26c8ed7007e10bc1d64cfb86961d346818cfb24d64c8a9cbc5270f2701643c9884e93fb0bb41b1437984ba4e443e386bf11021cfc77c8eef07ba0a843028615047a0c8c0bd834b0d4e1c9c6de803101b24e5c1d6841513fa1c141d487550702230c77188c5008e1ff41bc81510ade4e7e02c849b2737)) (q (ReplayFast.packedGroup 6 0x1d4a7d9c5a3259516c640185b09f1b460483382d923713b8e01c803f095a11222d8c5b1007e21a40bd8ee31f1a168c03380650022016c3e98983128a4dac3308703132a4cf406093251f66073a9e4c1bb1cad4f161b987ef8ffa23143f79256a77b00e401e8270a777100c92053b9836e37746d193b1830e384a771c5b1007e21a40bd8f8d1dc61f4c9b5c983128a198438191498d1a0d448a44eef86ba23c2771c03f10d21f4c4c189950cc21c0c99e8ee31dde4c92771c693267a016c00b806b0c0a177c2ee86c11dc611941e1532586a20044032805b0182251400a806904263ecc4c081bb0ea63f3c46188c50ffa44fc13d83769f672614009801100b6005c035855b0aba25f40bf83c712f225c40b980b7076a3eca92bc24124ad4b2e3028ecea53b094432b4f8d9dde3e328d0c1fb054209fa8cfc1b7207e3d5c0c390f6a26f05cc96750f98d2a128c3634fd18c0a1a443614f8d8b623e3416780650026004402d803d06b603040bb836321f244dc0d08fd0a31b13242a25149848240ce3a98ff3a5964daa414c89d10513e3602d85b1059e019400880c106c60d6c01d80390026004401e8271047e05d47c6901b205e06847c54f8d802600440ba835b00720b4c7a38f8c9f7b06ec8ad4f479e6e3d1c0c390e49e6f06040c68f369f1b0d04488817325353d2e01d8039007e40cc7a5818721d11fb61a0929d0fd93c46466927106e5223699287528eb313649d845b1900616c43ac8605154600fc4348a930fa6263c4b386890c9a193c2f18039007a00fc13682710d7e0d2c22189c5082f198c385859d04820afc1a087ed0fe6234444e886d111a16cc31c8419082e36c26dec2bf05b9210e2c481088b633bbc2d88803807200f4158824704d916c62d88dbd1006210a6dec0650022016c01e80c127763ef23e9c7131e2116c62d888030fa5229e32586c69007259c01f8869152600e4507839b138a200c9dc8442900710247f945b1807200f48a48f8d007e21a454987d3114e3c444c785b102f6259c3ac860515461a24034805b002a084c2ce82a1231a467c9dd916512ce1a24788898f231a1bdc26180650076004402d8dbd01822af47c4872112aa0b4c40186e1100a22b28cfd3c50e89463615e8241069a0d04140915d8fb21fca8a4c7d3114e1d6401c803d0d7e09cc7888362914f00fc4348a930eb21ba4389873b141e0e6c4e2806900b61d643028015042600fc01c831d0266229c22183f914b6131c2a18855118a1ef49dd81ac914f1d6401c803d0d7e0d8c13947d382f6259c034805b0eb2181400a8213154600fc4348a93002e01ac3e99149277a229c363918d0d2a09ec4f083c5234211448cf48a792ce0a8478888a70e16263a453c5e30b3a00ec01f8f11131e4f249dd903322ba36f44aa82d3060a2af43ff86f70e4222dc26188a6a7933c443a2898f0b3a00e401e803f278a0af4120834d06821fb4468886d0b66198c4e284430caa4f1e1b18270a78b019c009805b0dee0c74278813ca5174a2c37053bda29200fc4348a931e22263c38593bd12cd4526034805b0eb2181400a821312ce1ba437c87130e761ce44c79149063a4ef47f980670026016c09e81bb14ee4efe2ac8596a77b1d642f1803f10d22a4c2ce8039007a1afc1368273047e0d2c15f83410fda234443685b30cc627149dcc49f1fe702dc4f047d38fa6283a788c03b007a3c423e9c7590c0a178c01f886915261c249dc93bf0fa600e401e8f8d9fd21b1a3e9c03b007a1f4c4c78f11858a4ef23e9c06505422a8c4b3868900b600e4008803f03c61f4c4e28f1108863f1c20480c49e232a8c4748065007600e4017801100b6005c01f806b138a110c20489e1078a03147f98f8d1e220ec40a4818d01aa48123e9c7090b3a198c2d9886d11a21f4c9e1c24105014efe389873b131e4eec8a4c03b007e40cc16c9148a77706dc49b53b98eb2178c01f886915261afc9dd93b9277d4f0646887d2a77f00ec01c803d04da09cc11f834b06820af415f898f277b0ccc17f53b98b3a0194008805b007e4ee29ddc7590d7e178c01f88691526167403280390022016c01e8713131e09b4139823f06960afc1a093b98fda234443685b30cc6271424f80c51fed1d663ac803d1ce21d6401f886915263b549d6c5ad1e114e8e10b8e84a7374e8c02c47599dde1d62902c059274602a28c1c69509461b02777c06700ca071a4aac2d905b60dc2421c03d007e460a3acceef0eb22a8c4218713131e283c01f8869152600ec02d8017007a01ac49b811f240a410c4aa839b078a271434a849f0d81481649b803b007e06dc81985ad20794126349877aa08300e401e86c31fd3192c1364eef8eb2016c00a806904263b5e34b82b10d851d66507803f10d22a4c033806b0d221774360875908ca127c25183c1138a29dc51b85390736143490247599d9e084434886c10bba283c01f886915260194008805b002e01ac0bd89e1018a0f0c76b84b91dc61d6455e4ee3a67a4dec279830b0e913b5e1088967007e12b429589c50e920e6c18580b71fd13b3e34885de9bb3472c8bf85ad237d210e0bd8843157a4cf434987410e861b0c360877b0b020a8453b81bb1b7b0c8c1b2833312ce263c12082bf069a0dc41a089cda5021fea421c03f10d22a4c42189e10d2a1b04240849f138a198c507839b14b6) (q (ReplayFast.packedGroup 6 0x1d12a37c785116551b60b38540a8d708f430e53658dfa179c398487fa7064d92423c403099221e443f930b26e6211c2a4845d034a13aaa34c4c90a1e4904a33c4e726ea215aa32c15f0259518e3fb8854a8c3023c064545f8bce4de63319378a7df4fbc932545d83ee0beaa2dc8d328b34c2c9325457a59248daa2ad2cd0ea5514e1cd920ca87f06e40b7943ea7074c2c3c29382a8a31c4c17e544f826a1eb43c1544d837615caa25c71524ed51261fd845ca88f19d43b05445811e4d4aa21c08f018551063508778a87f1514a1ec8530ae550ee2d9943989b650de41e8874a86b15443b054338cca1d42a18d2cd0ea950ae120942aa85f1994a0e942da59a1d42a15c3570ea650a69b18344a84f039c063542590522162a11c6750ec515c62898570a84303c40e4541f8f0e15c2a0ec4c928370ffc2a154198d3e15743bc54178e1e1d0aa0ac23b0c3950362018542a7df136c41c8856a76b1bfc289872ea7230ffc2a3537f8bc616ca9bcc39b0b654d461208348a67f08ec310531d8d3e1de298ac0e5018d11de3248476a59347243969230a58b0e041e352a78bce1cba94bc50f0e5d49961ff9240a40b011ca064f378062481213cc68f04f1024e024809293b316849f748458b3e2112468c4b3272123161ff9296917f013498a48bd80724a9a2e0c5a10b8122de3929350916b1a3496448af86ae49923bac59f0ee922b63a6931c9157063c79b47918b3e1e42454c04d2769228e11c89d8913b00d49bc4893806a4dfa445c04b258904c601c813090ef02240ba45d58b3e17522d9c59d0b65048601981208ba3167c2e841e7806a079a0f2c03503c90e7e01b839e873b00dc1ce43a1806e0e82052c0310149029e01880a6814300c405040a38062028a054c031015104d60218134824b00cc0924203808a080a102c045040908060228200824f00cc09341e9806a07a2103c045040d048e01981228773011c1dc43bb808e0eea1dbc047076d174e2cf85d2906f231441b486f918a21ba435c8d1111521064688876901b234442047bb91a21eea405c89310191e76449879c900b22bc40547a7915e1e9a3f4c8050fd11f0e40287c28f7320143dc484790d6211a41ec86b1079208643588208f8321ac3e047b790d61eda44dc89d267d221644e889a90e322dc45a47e3916e1f8a41cc8b71071204645b88708ff31fe440848838ff22212428c7f910a120ce3fc883290331fe440c485f90be220a3eec85f0fb91f4642f87d08f97217c3e5400f917e003a404c8bf10111e0645e87808f9b22f43e646e1915a1b82448c8ab0dc1223e45486e09117228c3704639912218e23cbc88f0c711e56445863880b31e5c02c478f8f2a01623c6c78f00b11e0e3c68058801f1e0c00747f78fee201446d876ea60319f42cf930090ab05cc1a186df068a18dc36c86310ede234c46288550a9116d62ce85b48b6f16742db45b98b3a16e29fcc04f27f14fd602493f4a7d719b49f553d98b4a4f62824c74d20914d4e02493529d9f168c76751eb893e47aa9e5c66b27953b8e3358ee282f71d2c0bd5385848e4e1299ec74d26794c6e2d0931aa583013c96052f58e964bd2a09c68b25f104a601d81288427013410943c7809e0f1a1e5c04f07950f1602783c48787013c1e143c9809e0f223bec74d0ef91dee3a6877a8ef31d343bc477f8e9a1dfa3b2c74b0ec902be01c80ae83bb169c0ee438d8b4a0e32097c03b025d04ae01d812a818b012406240c9809203222f0c5a30bc14a2601d9288827b012c09e40c78092031a060c0490181030e02480c2825b00ec0965411807604c22e1c5a10b85171e2d085c68bbf168c2ef45dd8b4617720fcc03d03f10e9e01f83a6874b00fc1d243ab807e0eaa1d4c03f07510eb601f83ac8b8b16842e245c98b4217223b4c74b0ed11d9e3a587668ec71d2c3b147618e961d829fdc04927f521a63338868900719b44015319809a4c6291fc03f247d20964128638a81f05cc94d923c8f031e04007540d87a21262049c0c10122024c32b540b80b204843d2878ea813402c0d09134a80f2f3c1528d92a80b0f1c2d283890ded3cbe797900f030e4242a01c6f7022a4ff2a00c4cd099e00b29ffd15b23ae15bc8ed53fd8c9e4ff23acc14d006e1d629fec64d01324bea415d15b23720dbc8cd47758d0a174a30dc68b08b21dd430d882aa7f7039c23193f4a7f30e1c1e253f78dca1d029fac09301854b2e2d1821125954fce388860d0e814f7e9ef93f1809e141a9f7c5a70c9e07e41364d798b3a167c6bc53ed87f6120c22c53eb8572129a9f4d1c927cf0dbc8bc507f866e41fa2e0c71124de17028f3c13923cd4f969f2836f220e060c7af53e5a0b6060488653e38a064f863738744a7bf141c281838907894f7654a85989edb3db4834818d22c14f6e0b281d0a7b30f9c1f6838c952b14cc54a53d78302063479f53d582b605643a253d38a6214129e8c5350b2d47ae34a840908f5479e2988506a0ff0cd403c507b8c2e0cd43a14f91a0fe3e44228907aa1d33fbc8f5845123cd42a67d38f0f030e3e227e3cfc72152069487453cf87363dc2857d0f1215e06947e550738032006c0bb4f71a0e644840c38f70a79b06dc0dd8b54a7971a5424f86c6894f1a5425386c6a6af1c0c12093ca91874d5c46153cb8d1a40ca9b5c6e709e21d12992c7030cc2) (ReplayFast.packedGroup 6 0x58f631d8649088558ee2f0861c889311243208440887b10f42168656ac730574095480f87b20b6423e81e50f96203ab1bc7cd040209d4060563581aa00c402180f90f1a1e94b1656338c86195422240a9831a02a2b18c3f3098258be35d86b50cad58b60c68122ac5703ec0c08122ac53161c36356278e3217223d8c8190f6111f626c837b073911de23b847c8fbb1a643bf42ab8f1e1f741554653ac1e194ab12c56f2461588e35385f7915a0aea101c045006a07542f782030f9a1f143c185f703cd1e861ce87f90f41588607984c0ac3f10d4260561d81da12fab0dc07700e614e2b0cc437098155ce0399572ac2f0aec11c823b0e9158561f483c8ac2718ec3248444ac2319e4a97560f8ada072ab06d2810ff60dd23e3c6ad246d17be01a85ef0bca1f1ab05c07700de12fab04c5e5073d581e39f8620ac0b122ca799170ac07040c09554f381de53cc15d52f38cba4bcab00c3d50ddd57fe32e95fd8e0e0d6c3a955fb8d3a08442ef55f98cee1c5c3b44437884e10dc32b55f7844200d40218145111157d611e83f50e7e188aaf9c14d01f2139409a55f190fa223a088c1110ded57be07c8122abdb0b1437b41db83b607e2af5c1212bd3001405055e7820a04aaaf2c3090ded0c5618a86f68f3f1f2c3cf55e38b7e0ea2af0c0fb030e048aaefc089015d1eae3e587aaabbb0e0496286030751576e166802cabb3021c07080c2a6d348e49409368abaf1ff43fd925f24724da2aeac6f30639574eae8889b0fe6235c9b455d18daa1b74ae7c76f2b9b49841a055cb846607e2979d2f30ea157260778002a5d700fc97555c78b7e0eb2ae2c8710e61570e384870b0dfa2fe2ae0c171033156fe26484c519d556f638f851109cd56ee9459256ab733be42d955b786163b3aadac15f05da0cf2ad9c033006e00d482155b187ba3baa418c85f10613a0e76d8e830b9e3bd2ad7c0e50516213404955ad8f961e3aad5c1b716ad56a614580c0ab4f07045b055a58dfe1c045fe55a3a802140aad0c72126464bfc3c8559f810e0302962c3e32589567643888d4ab370ac41b3559983aa0792acbcdf305b639ba950c24125324a841a25595a48e15d2ac9c35906e956460b09410a9db0594a768538ab1f0da48a7558d8fb61d52ac5c0e3018d562634d9587841e1782ac2c68d0edd560e0d28fc4ab030d2c933557f823e0b7aabec7870ae555ee37d8754aaf314342b955278cc6549aabbc79d0f5155d615f834d068555ce03682ba88470ffc2115571823e1382ab5c8892ad54e869d08522aadf1c6c3b8556d822613440128176aad7213c29155698e1e1d02aaac1732aa9559e06c849b1d820292ab2d3832ab6234c42d87730c5e4902ab1c35d2a7d5586085813caabf18bc2a1555d82f2439aa28c33328a1556e46c88cb0ee61dc431286cd0ea155660b99252aaaf090491e555586a253eaaa9c1cb2aa305e487b525386a2494aaa7c71724cd54ce3899532aa8f217442d936f11b2551a963c68d258d553634d83c10bb9552e1fa8622aa93047c5b755478ee61dc431886d9069155163308750aa870d5492b55418d1a1dcaa28c2c528a154fe3828754aa7b1c5c3b148ad8d4222b2a9dc70f0e8954e638e9386aa6f0b2c109553584824942a99c3330e8954c6123826e853b091c14e552f848e195aa96c173068d54ae0b79529898e1512a93c39b0b7154960fb8300aa47100c347845caa4306ec0db8b50aa3f1e2431c545d8e325172a8ec7512a371f6c3b85519893a545e20494bd8d3652f2a8ac6710e3249daa89c08700590d7e383835eaa234a6c42a550f8a1e136aa86c66528a9542e0fb85c2aa13178c2ef55078872195aa82c0b70d1e0a02a81c86b118154060398540a9ff4df42a34cd98992131c66c54fd880602dc3478458a9f74a6c1a154f983561f0c42e54f781d2110a614c35706a630a2a7ac4090ac553ce03981c8a9e301c41d354ef82ca1504a76c071039d53ae31b8548a9d31e1c45d54e780da1302a72c17921e509961328656a9031314a4054e38f4a1e32a70c1f729bf19cc2e454dd8ce20ea2a6dc70528664b3493254d9857e0d1aa6bc8710fe1535626284daa9a71c8c28694d18ee2491c2b954cf8eaa53364618572892f158424b54cb90b623643b854c98e361bec92654c791a653163c28750a98719843818750a983024406454b3898e52caa5fc16300f152f61e08474a9770e141d254b98d321de2926d24d0a8618a431794b78ea252d63ed876ca9671c149c1924d0a86234c317876ca963216443985b2a95f072c8b254ad875e139aa55c39b0cc61c2426284db107620d4439880d0b66139ca54c5e3075e1772a53c85b0a8952968e084e52181528e2f1850b0e5d52863ed8752a93f20f4465549d81ce0a72a4dc38107855266a0f88caa92f1d4c9b18342a92b0e6c26d841f103e20eaa15c16d285551a605b8fe28c231bec38f94690a1e49041d788570c221772a49c6fd0992143ca3a54918a9a511aa47c699291b17842ee82310c45522e0cf90caa9134df442a548786961d8aa42c4d921190d7e1af8752a9070e743fc8058a903143c273547f8cde1c543b0547d87ce0fa43a0547b908222c290dc3f52435184643885e30e5d170630885c0a8f30afc3b788a511a551de42d8890a89719bca25547587364fbaa39c08f018151c6387941707ea)))) (q (q (ReplayFast.packedGroup 6 0x5c16b6081c126b15c0e15b823d0d855c0637296ff8cee1d82440c6f311015b2601d96c8adfb019403381d0adf716842d196f996ba2dac2f28b64adef06ec72a56f582be5042b79c5a10b462bb457585e515d15bc62d085a31a0634442f28d0a9b6b36d40c68deeaddf5b1c3a356ed9d560dbc74c56eb8b421694b74c3ed07515b9e5a785e516a15b36b66816300ca0742b0fc0ed2c3d5b9637296cd27b61d12b71c30b0e855b8607684b8adbf1bcc2d185a700e6059cb6ec21306395b6e30a86c0a74f1b941f993a6a8fb1b94a3e56d98f9a1e0ab6bc23503f15b56a088df4ada7235499156d19c7e38e416c8ddcad9f395c757836f1d39382e76e8ef309ca382ab66d6c300055b061b096c12d972b9c59f81732aea1fd442d8545098e2c82b60c16d2d815b26082808925f55b1e2d085a32d8b01d4039861cad8701bc07780e913b15b060bc8e34ad7f21749b78342ad7b100c2a356bb82da55d2b5cc3f30d7e5ade07984be8ed31c543b456b58cfe5ace38d876eaa171c64a85534787d24d1a9d0c33d0e4e4e8409a4fd980863f647d247938f26147ab58c67324ed4d1e1189346ad5f0e041d456ad9016213a7ecc0451fb20c5c7f856ab8f4a0482b54c5d90e8156f626495bcad4f172411b9276ad4b19e413856618dfa5982b51c0eb01e6110aa7bc0f129ed5a8635e86b90cad5a7e07793daad3b13242a4569b8aaa1652b4cc4150aa1543634886050d81493639184c924995286a86941c8d9752843b646c98d9618ec36456978cd612b436048b78b3e22dab4ac55f26395a4e3c295fead231d44b47d46f0e5d5a1696685428407088c101516d837645b26decdbd0d5d59e642088c0aceb232444286aea90b0f04280547b8bea1cba9bfc8c124721dca907d20f290a48c274dc17322612b163ad8ad891771cbca3d85d0914b030423c488faafa22ea3f2d33324c91d6e9bf87e50e2e2b0c15f871515a22b2474d92f5158a0e6c331870f15ae22942ce96690eb62b3426383ff10d621b42d985f5111e2b529bfce9b1e0f19dc3b34e9b8fca1c3c56b834b0e2a2b4438b8ac315923a6c3f88f06a5931dbc31883409e0f59d45664e9b857e0c9c452859d2cd213563f18871270e0b7c26a87329b7b21c444c47e9864e36f23f2c7e515aa19a474d85e329222b143b08acd07fe2b24263876306964dfc56b88a51e0e0d842f18ac507fe2b242638ad72cd22b0c19382bf111e2b4493b85c32592077c41f87e905b9223e2f196690b3a198c1cd85e7111e2b4c40f86912cd7107c24086c0a5932b242638ad72cd20e3c26d850b0a1e2b2cb44807500ee0cf49644f078afa150c360885b0d221a4c46c966b15a53a6ea488ac50fca2b543348761159a0ffc56484c70ec64dfc56b88a52cd23a6c5688f070afa150c42b94b115a6167c9c382bf2cf159ae9918adaa963180434886c09e0f524456287e515aa2b245668e9b15a20ffc263854310b6236499e8adb246e4c8c3008ad29d370ffc26396690cc60e6ca5847e5a6fe2b5ca488ac52cd2197c3f2929115a217d45648acd0736131c1ff94b08fcb19dc3f248a58e3a5a3c56947e5a9222b149bf8ad715922b3426383ff2cd622942fa85ed15a22b4c93b85c32d1e0e3c0ef834b0cbe59a41b0825915860c9c15f82dd0fca1f7c40f886b083e1ab474d48a5acd62b3456484c726fe2b5cb348f072d0a2b4c1b08ac3064e0afc452968f8e3e1c6c5658adb2d0f156ca5c566ba9222b1456683ff1592131cb3588590a8559ae2f19491158a2b3456484c70cbe4dfc56b9669110a5a1c569966b06c22b0c19386af090a2b1cb458adb0e361cc4b46d59d0edd59ae33f966aad171574a5c566b95b61a04b3594b8ad0f178cb42cad70e3a167cb34836115860c9c15f88a5914a22cc398537facd252445628ac9159a131c1ff86770ec60d2c9bf838f07362b4493b85c90a86180c0ef885710b62b4c3f1859f06c22b0c15f889105ba1c941918acb0a561d129bfd491158a2b3456484c72cd24dfc32f866315aa2b449f7850b27e54dfe5668ac929222b14b428ad507fe131cb34854327de216428588732cd24fcc3a0937f15a15a16a488ac5159a0ffc56484c72cd25a14b438ad10a864fbc42c885b0a16207c46c841f090a2b1c3a0860315a64c8ca0c8adaad1352ec1d283810a015a1e26396690b66178c3a0850b27dd5a161ff84c710da4ccc2a154b1a962150ab41c87310b15a062d9841f2cff208443a526f875a0fbc937567d87de0eb2b3dd4650e8959e61b08ac2acd715745635669acd259aab3bd40d10b6232c3ab56698cee59a2b3ac1732ae959ce191850b0e8959a637c876306c259a2b38c17321ed55f60dd957cacdf1d34af65669acd22b0ab36c67f0cbe1244357566b95b21c1456456698e1a2b22b33c5e305421ac2977c67f0e3617d4977876eacb7596c46b5273836e49cc3b7566583ee19cc135566390de225aae2d5c511a959862fa85b2acbf0594a10565d8bca16cab2dc8850d614afe19992beacb3058429c550b8ce6542a977d2ef0d5d595e3828750acab30846b45653ac9a056c09e84f10626592ab28c6170b6201e2b27c4b70982039c23f564d821a043cb25c7390ded04de0138021026e568ab24c2d903c9591e087810d0ded591604380e1015e5764060964388121a8cb0856418d3a0a62b1fc0e3038d) (q (ReplayFast.packedGroup 6 0x1d84a48857f1dee166e0bc86450ef229b42d085a507561b943a281b10b35309e0ab81c698470194b61459b8696191476a8df51c6a136461186c10b363c22611c6450b42168c49086191ce21b1c16c825d15c2061c6dd4a6d82ba50422cdc59b0b4629b43968cef1aca570c6138c231aa20afc0b8943b823e4d661a181970f6e1fd2613c5e51aae309c6ca8de1898e0afc39093872da535962cd85a10b4635dc60d8d491b060afc0b8870d098e1c84945834299df16842d18d0d19fe179468341e783ce3aba534d6fb2d82203e2f685f516b1079e1b08d65101e19dc00681e71bc2395c5348cee9bc3191437286c10ec2161cb844d659cae29a40f386450b421b9433b8d650d865c343a18df504ba30345ae4d659cae29a440781e706c233be37287431bea5b3c5368cd584ba30360c68dba94d329a472b4bb9820a04ba536d43b2df529a61b092891c1e04bc082819f1c69203e78481e783ce00342d085a30dca19dc3b0880f0c3e08ecb67480f8dca1d140ffc57b1e05079ea3883ef07d20fcc1fa807700ea0d8449086450b42168c2d386770c321b1c12e82b12822084c76a8e711b763bdc7708eed1bea3a1c110841b03aa203a006c00d26b1070e1f58926837f16842d1823d0c3e01d419e400d99aa003439383610c9e16842d185a70cee5bccb6696f7037a06fc534970f04da08e4ada833d00ea249cad981c30bce17c42f98d65181629b4677878d0562047c95182131772377c6f081ff03cd070e2d18c0d038633c2b87c5a10b4e5b5ab86c6e50cee5c343b04a69801a3354b6696f7037e06f4b7981b106c2168cb8296cf2b2209645348c0d064e36a40c68de494d316842d185a70bce17c42f98d65181629b4534878d056e0ac419392a304262ee472f81e703fe39dab7bc5a10b462d3c2f38b4cad9b5b3478456f3ad9a3354006867704ba3c2432285a10b461b0c6b4cd651ac617d46b44d658bce17b46b256e5a5021f7ab66ccd5001a1c9c1b086450c9a16842d186770c325c3c30f807507e60fbc19e86c704ba110cb6696f717b55b367768ed5083636eaa80c3272b8a4c8a721c021015d335600687270b42168cb728cd507e2390ca80861e9c8b16b4722543b864e5bca405c80b0f5d390eb728cd507e25b34006872706c216842d386770a825644039816703f25c0472b8f090c8a1684a1d86c304ba3abc6fa8e712e1a36ec16c818d15d1380e02380431c053356b72800d0e4e0d8466a807500ee0fcc19e970899ab003466a85131ded3356b6683612dca0034b8997190a225c3c784872d19aa5c54b8b8e3f061a390ab8bcf090c8a19dcb8b570f801a1c9c2d085a32e1d5c6e0c08e34ae335b3400687270b42168c72597191dea5c3eb878618ae33191433b85e32e2f50ec15b86c2ae2716942d083a90e4e168c2d381f90c3e5c4c7258ed11cd63bd42d681c116455c4e2d185a10e4e187c2889709067a0564b8a8cd51e11335e0ac971499ab16842d18cd70bce3352b66c67706c25b94479800d0e4e16842d196cd2e255c5637885a30b4a1414281846507895b96006872706c216842d186772dca5b34b7e96c32e274f6c0e8807500e6187cb84cf092e0b3bdc3968eaeadef0c9c75756e5801a1c9c33b97112dca395c39385a30b421864a1d8f08adcb19142d085a30d821b1c15b96df87ea187aa1dd43b03825b062d085a329d72d8c2f38b5aa87716842d185ed0bea07045ac53a5a9d60d1a490c5a10b4e08dc0fc45ef8cc60e6ca1d439f89b23b521bfced509b23bda1b8c46b2bb1070e08f8df4801f0ae4363400dae0a5c04b6083610b42169c3728677001e0dc4038806f00ca032cb6188ed03f21d04ac888f306fe249cad98e57038639c47848ed50b42168c1ed85ad04462d6c5ac892100b217bc3fc8eed001a0e7a493c5a10b4a0ea21bfc0652d860dfa479c06500de03b407989d886e319dc1b096c106e25c12476c5a10b4651aca0a96ce873f12441cf437186e24f2220bc5a30b4a13cc1e3400f8dca003c0e084170e865b3472b44178c8a185c20b8065057227642e6c0ed0d8d105e1b8837f8382395a1b8d6fd2dc9003e1a5800f0c2a185c1bf85cd0542097415c82b10d7e169c2d182130dca23b44798417124e24a49d2837091e71b9447888f3274a0712476c6e511d623b404193a5a0fe4f54b6f8744882f0afc2f182410d120d0420b92810ff64e94aea832306e54e9632686e500964f549758079088623da2e6c5a10b4e185c0fc86150c8a193c363826d007210d407680af2dca00642e6437f8c2e185432285a1123e248c1bf86c713b203b4b7285cda0fe5b3a1bfc5a11246168c48f85a70dca0ae4158807904264f5419b95d4801f0d2c322859b0b42168c37287430e821b0436183232d9a5c0c0b383f105420ae41588083038a0dc4b7b800f123e4e921b8c927125201e20e2c8f111e601e2041c8eb11da01e2007c70b057e17ac2f482410d12495c3f987f125021f643f187fb04fe4f0c16f82dd06e201140ff85cd006605242d581c5270e226c3c680ff06fe020c0075705ae025b042d086772e0a2d74b8485a10b465c34b87861f00e201d41fa83f303a25c4677b8eed0ade395ab87c06f00e60adc11e81d12d9d5c3632285a10b4a1b043618f0904b239c42d68ed52e1710bc1f583a6ae1316842d186192df63c22b83c5e51e11) (ReplayFast.packedGroup 6 0x51c1bd84e507425ab4291452182be3c5a28ec3a52f4e0ea202bc51d00ae1482bf8c3dd01be1e0abf7c3f10a795b961a696e4af270fbcbc94f179e2e5d92bf6c07700e20aeabf5c7110b855fa634a82baafcf039c2359442afcb1a54362864108f55f8e3518478ab8f0fbcae357e18cda1b12befc64b0caa11fabeec0ed086a577abedd48f0c314a3e11d928e812b025c04a8656afb31a5420497d78cd6195ab72c2bf2eae5b9416f57d58cca0ffc20f53ab82ae4eaabe9c66b081247acbe8c28f2f9f039404957cd87f6107abe5c2a50d615f263879490af8f141c9b58500af8b0f941e257c382ba071abe0c68305015efe2cf867d110d1da63378768af7b236c3b957bb8cf210faa6ed4dd0889110622084450ce25ababdcc8c910e616e2b2ec65b2cb95ede1a98342af6b1bec36552238156092c04c5219a002488c2289218af671a442ee57b1876a179442257af876a179c42255ef828257babd6c889109e1492bd5c6670b85044e16681148223044c08857a980fa033405157a78ce2170abd2c437015d5e8e01b83d711115e861f88078af3f0f9c03c579d88e257629d7c123275e148abcdc57f03955bee07696faaf3311ac07380c2a737061c03f80d927365e120e4c58903915e5e35d8622af2b16240b2854084e70fd4bca426984d2190c13947b1826a1ec41dd55f38896030a405c4d906f657cc40583a0af2b0594bad57938b7e187abc8c1872f055e3e1f783a8af1b0fa41e356b1ad6207e2bc5c43b015d5e260b3873f07ea14f2b55c0e9015d2056b55881487030e041f183a4af0f0fb429c578581b2106c051578380fe028abc0c55f0efd5dfe1e883b6aefb08f403c577b8c1a199c3615779ac8e04f2bbbc3130ded5dd61f383c2aee7021c07080aeaee3040c09e576f860a1bdabb6c23d06795dae082973cac03011cb0057698026006c03c57678022006403c52bda57a04aabb2c10702555d8e03680710a81520e1f880f109714af695e810685e3011c1bd948285cf08f430f412d825a0b9c17886f6a8cb0bb4a32408b8116023432b576189ea5d72bafc3f102b613d429c55e387de578ab8dc033029a0f74b8d400f8cda003abaec15b2ac15d6e01c80e900f1118e231846d0cad5d661e7837b076e0e7440488148eff1a7c3bf5757869a495abaac6fb0ea557e61b095f8aea70e141d5479f8cce460a147c285051e195a053c0a70f3e5662ba8c0fb05b20482ba7c57f039116f62de8302ae9b056c27a813cae9707540228378ae931f44102574780e201bc1d4802b03f15d1609193af0a3d5d0e27d810f02795d0623793f4ae7f0094062573d82c204aa943c071250d5cee11e82350b855ce62389442a51f03cc94757378512084c01180c4ae6b00dc1ec88889e2f0bc4b7a48ab91563c5c0c28f1cae331c5c38a81f89b435c640c881851b415cce135827101d602bab98c4e51c195cbe4378878a56b4ad4454831a81530354054572d86665bd2b95c08f25f55b9e0dd96e716995ca6714856f1c4d5c9e2b78ea68fd71fac72f8ea105b63792b92c0cf1b995c8e199970eae4337740a68e4aae3f0b5c0a58120ade7179463e53a3ade64e8c737571d82a205246f6571b91121ea4091559f81c2567ab8cce1f030636aab8bc07f01413a367468ea106da3a2a746c36b06de3a32ae5c5a10b4e572ab89c1610a815c3606f80d11b99580e17e831b1cc30554b014de782ba07423f5c7eb1bce0b546ef47eb85ae0b64730432d91121fac19657039c7e39041b48e3c801b19dc372800d0ec55bee21a80aeadef16842d28ed2ade7088c10e8e5a83d356b40f44e65806e00d473256d383aa0de2b61d6c3031e06146ed56c39bce060470f562b82be579aaf5c5a10b4a0eaaaf4c0d501ba36c2ad9c6ef0f1a1e6c3d295ea824f1e940934ed388760eaa768c0e505160aea741c4171b5606346f34417831e105a14ec30b053939d600c805d015d39ae177970e981b3bac2b78ef48b37021c0624417832236721cfc39f1d320864742439f844e087473a41e787ce105a09fcee90ade3bca07fcded0ade37aa006c0ff001a1b9433b81ff0ec103fe2cd836103ce00342b686e50cee5244b7a813f0e4e1d0472b8df51dee05242d085a507565c3c1cf80ff1cca369426c93a901aa212c0c687992bd21d62479c18101f61d6207fc0ff073f16842d283ab029223ccaef8ed509b24ea442587a52c5638d207fc5a10b4a0eac1cf80fe8843226c3f9834681ff5c3cb7a85a10b4a0eacad98c0d164624145708af7163e078c3318ed507fe05241ec93a90eb2213c07d80ff1112152406a80dd084123ce322807111e6003c476413f8b36395c1b081e725de06fc33b800d2dea16842d286e529220eacb8786450b46169cb6191832e061b0c1e2833d04ba0ac409f8159042637d47698c0d0b42168cb69839f1cd63b4474185ad16b15b4e2d085a3164a2c8c2f38b289da73bd47378e0d1da636e474283d909b2085cb1a56c386c2079cb6081bf001a5bd437294911bea5b0cb66ca691e115b0e0c6971b2bbe36eab60c06f00da0cf2977c07500ee0cf2677c65b25dd29a62d085a314d1166e0f383610cee058c61181c683cf0034372867703ce166c2c487608b3733bc33b86e5001a079c6b28ee51d5e0d843b094910afe166a6b2c58b0ec133be75781e7001a0d8437286770902))) (q (ReplayFast.packedGroup 6 0x6416347889ab2071d4cc80d8f9118163fe39784d32cc163f60b898c2b1f7178cafd58f9a5024ccc1a89360b1ef013402785e0b1eb0a9434198d1278606841bb5431a8624eeac79c1b7168d3b067608494832f06dc0b78196b1e3076410958ef8cfa17b438e85d2b1db19cc2e258eb86ba5ffac74c033006e1382c73c5ed0e3a1cc2bdac5ed2f6963961a782a53109638e0b8834f31a2529ea5387f4b1c3066c17087e30f69637e1c295e2b10f05cca94427fb10e09fac4dc59f31356376083812eb04f0b2cc1358db82e66366c3798d7a6fa55d23f3c83d0fcd0936127824d0059635624297cc8d530e6c384859d07fe197c439881f11364de4354841eb1a7045c26e58d184820d12c67c87d116d63361a78b74aaff0c9cabf58cbacfe108ac64c34f0482631e0b898af26fa0d12c42c24131094a5e37f9296b18b4c2c92f98c38a9218dc1a258558dfe6152a87c4c52a1d630634098a2b17f4e943ef58bdb15e4ccc3ef557f857e55fac5dc39b2cc162e638f8730b16f0d343f458b5a6664a049b058b387521122c58c211063162be0b8986eb15b084418e583fabf660fc0e653a5a6664a049d258ab8f72065a94bc71f252d170e2e185c904760e040e6924eb15301d4c53c0730c45629632d85f50d5d628e24286aeb1431a042fa865b07361214b309663acc61ababfcd7f930dd627e3199386b13b061c270589b8e4a4e1ac4cc7f32a131f64442827f0d6207eca845897869e2dc2c4ac1fb25bb0c8c18c479590221e5236ac4c70d06090432f986f25ba1b5436e9880b1271a642ef58918a1e1372c40c85710ba4e1c9b786350691135637f84d4874b0fb41d2586582e64e02423c3b5108e22da96ec3ff25b91dfe2ae877eac23091cc328679048e1684a7081f72c2161962d0867329c26194c40588f82e6100c9c057cbaf96044432b824f02fd623601e803904d162160b69884b11705b40b98b48b113131c0b983ff2701621e0fd85deb0ff589cc3f85c2b10b0d1494087fb30ed620e25483a8b1035384a85987f87de0e92c3ec49d30f7102422255258e325492c3cd6c1256161de0db8376a5bb4b74c375875a0c23d9c0c69154b0e75414a94914da6161f52861c19322a90e0e1c184128fc31c3408f83590fc13f961b590c303463f9285fd14d1fc33f8485f58718312438a99cc6812671414e6be85e71b113d768299101030e3d72c37c4c730d161b60b781b7202d452e0db902c9ec3442c8a581831ec161aeab9984cb0d30ffc2a45733811602ba138d733011209c2c33c86b10d961961c18656b0c718ec324843eb0c30e0c1d5585f8e12196c2fa84c707360ffc2d996830a91617634186b083e307c40165305804a4c12c2dc05910661252c2cc07130af01d40e358558e3e143c39947e1836e0b7c1ba87e10ff9614e1178212b0a3398417f584f82b604f2c26c0ef038d612e1089640b09317b46bd5847822205dac22c4c70a910e2e1c584d0aa935524615429f85324d4c14f5843874a5a9eb53862124ed4c6e98d98418b86493c2e4533f8ce609642e185c907de4cfa462c71b0e46336a31cc3ff0c72226c9b7885911894c3697c84c9261960fe11e83e90c4560f633686c6a3431a4436291a11d9d60ee16281ed304d60e610895fb063260de2f183230e6160d62f186b0b0670a94b2d5831a2b644540d08fe6b05f156ca20582d8bea5ed2c15c697056219b4361826b3053178c0ef9824b04f093410681dcb04b198438185b4a4931c6c37d87fd0ff61e1491c92490ea55ed634197b4b047083c0ee5821acb61c6c1b4981eaa3f100ca8f9504b03f17d4ae2d5c52d69607637e87031a25108612086890841606e11e8622acb719fc32d96b50bea596ac03c8c10c62601ac0cc2470cda195a2a5c1730ee61dc4318862f0a95605e1f483c2a69b0a949a658158046009c0bb581387fe600a4fec4b313f9603eafe93632a851fde1a787f6ac3303b4b0c56518c2a5942be5c651301d4ebe0a693ae85e30f3c17840a7842e029a096c15f025950160279404a78b0d349e24f1787a63c5aa6ac70529a95ed632e97ca90170f4c40556358e365ed209bc067026d57460a196348c5b18b4ae853ef898e4fbaa3ac70928e9276631e89d8a757012c9d5575182965d42052c0d701495cde0729736ac5b0524b16447d87a611f2b24c2212c91581e11e9606abbb0fbcaee53658e3a4d92c08c3ed0a795e4e11b9792aee311aca135223881a488abafc1552ee15abe2c0975ea9071634a415599842e5662611c63d1845598632d9660916f1a1c45b54b18cce52c23bac7210ee91e463908790915308b4454413182ba04c27ecc15d2bcd166e0208fd887c70f8cb5740e181c2166aa70c71929c1526e1f1949a82f718fc0bd52c187c64b02c07c111012f025c0bf580d869a0a949e24fe183463f822a5c3450dae152ac05c85b0a9160165908ce102e20d3c314862b068a1fd442d98048fd31c043f45611ac2210ac1365745829a5d12a98c2b12a6160269b788cd0ea9601e9408340b00b3384c01c1710a8d54f61b0953cb0030e042ee57ff836e0dd23fbc1710fee0d12bfec17129fe0d12bfdc85b0a8d5fe69be8346afef189431595ceafeb10d436357f3816e1a3c3b788d70fb220a4141863708b95e9e1fa8540a69307341089348a71308e49c456ad87e61afc11d86229e2f) (q (ReplayFast.packedGroup 6 0xf401d8300977b1c5caf64baba8b61dc236ac6911755170e9839264853f170c38d84d518160a7c36a834b294e30042638bbd2b25529e36a836118152ef60b898c7318a18c4cb346d58b86302ccb086d497571804c0092768dab1354aa78c0083cb0b0c16087810f8a079214fc4d5053e2f6c1b0829f09aa553c5ed45c3977a170c6a286d506c2659236ac29f18ea1c9c9488d67073619dc3b18717182a0c9c1a6989c8b8762245de8bab2afe1b54a53829f0b8555fec4483611779529e14f8bdb2afe2bf25d5c29f0cd264fc1a588ad1756131c0b994a6975722b414f8669175664fe38b9434b1132ef4c9f9888acd7198c1cd83ff0d2619a4932885910e6207cb359378b27f1c5cc9f5941acfa0eb41f586c0b27f0a7c2a8993f23b959ae2f1966aa94f529cca3589da372474497783acb1132ef414f85510ec92ef614f86ff32820d2c5de8c751a8a35d43aa88c1266662bc5ab4e9b8a1e48ba5dec8ad06960a7c74d8bbc98e70e6cc4e4bbd98e6350c5de824131116506cb4834f053e2bf45aa9941167d65e61d69977a11648bc26c920cb2eb03a40015969853e153c8ee596791a61dbabffc32706b25ffac7ec67f0cba1b2aac9c4d515cd54f6193959296f30d743aa46e186ea1fec91c956e853f302c14f996909aa5ad4469930b24be54f460084c715ce64fcc7e429f853e1b84cb3871b09aa30045bc82410d1a1fdc57346e1853e1b84cb45973897a5032370c6e11815135638d84d4b2e31fc4cba46e18e361bfccb884c732e60afc1a6862d8c5a1b849c3936f32eb235496459738e96303c34b81732a8e15241fc952eb2e31c6c60084d5864e0afc1a6996b09aa18b631a862cb2d72354ab75969b2ce0a7e605829f02f265accb4596f8ee205bccb6c4bd2a5165aecb081cb167e0d3c0db816d06c24392cb4c1790396653c5ab5967853e3514cb2cc152afe2d5acb1c1b722ed65860b99547310d6026c049256b2bf1a341ae958d0edd65762b39232b2b7476c8e884d920cd606634b9818b2b31b9c2845957a2ee471cbe9c36f23653466be993ca849b140c28386ed0de2133c266804f0499304e2879058969f1c542e447e9854a4bca14fc8ad1a321fa436a84c71d36304c14f957f169d0a7e68c87e932ae0a7c36a5957981e34fcabf8b50b2ab072cca9c179036e05bc87b58e3a2ee422c0c68f7e8fd322b474d87e9098e54f45aa98e3177954f633a953c8fd3346474d8d3f0fd2350aca5d42d2775304e6098d6f326e2ef2c9fc34d32a53466ca58e9b0cd664fc68c81732a7a22b4caa95289a3305e40e587270a6e2cfc68c81b702da143c877595590ba4dbcaba994732a70d3c573595182da4a82ca5c8ad3295653e0db994d82da43daca5c1cb02f25a54ca58bab098e05cc87b81b7161e2b3c573840304820d349c04bab8dfe30045d5811f167d652e74d866b2a7a64faca4c3610ec5651ec68957516f12eae5d58c01328b0c9cb724e9b8e9e302e2a98c0b02f23a6c59f592b893e64aac9fcb55036e2d542a9993e849b093432b587b8cd6127cc3d5943a6fa54a28a6d14d2a09650637f8665322364043a858bf893e61ce20484428f8705cca94988f30e621741b687c3253162f61f583acb0770d3cc42557f869e54e60b884c70dfe0afcc5f957e969f638c5bc429f801a1d345738327301a0afc56786a12c86091ca97840d053e215cc43429f86ca1a8426386ff2a722d3c108829ea87b1ee40cb543782da439269ed43d2775302e0db993e8fd32cfc1628a41147e1c5c3a6800d06c21fa4b378d3d098650dc2878d19099e63946058baaaa4b0bec290830098171a84c1d93092a5d1fa6a92852128b9025604a98468fc3064c79946d5967e300419382bf0fc1170e37f85c3181e2d441ac98bd2afd170e37f8677001a170c1a78171315e617c42b87e310e255fc60587150daa143c94b991127dd170e33b84c70dfe1c9c5738327301a0d3415f8acf06ca091c932885910ae21cc3f1953931761fa45a78b4d03be612c38a85c2b27f072c0bc816d21e164f6a1e9528b14f5e9c1fa98a6b2771a642ee5939a89a05cc431930b2a5154be33b800d2a5d6176152985ca86f1bfc2fa865b32721cdc19182fb286e0bf2c9cc8b9116621cc41b85b509ba077c08b8300b26b0fb41d65285a50a5f32c7ac34d064e6366b069756a783225c44a88a124be4f04be5d27131e92ffe33785c88d670a943594beb8a261bfcc5d85f5287221cc36b88b90e5d1b5637f874d02e6636436a8bff16f21a84a2083652f96157c25b993517d564de193980cb26b121488c46b38d061acac3fc03f007a1722a1bc11703be1374a1b85b483e307c4c3f54398dfe0e6ca1c98bab267178caa65475898e51d2a36d2ef28d964c60b698d0b1231314c48592f816e42a2c96c13b099e0452a9cc59f2a711ca641c87050b3a4de41cd93870e52136ac95c4090d2a19ac23a91eb07c6110c05580ad01816276460933330de131c46388391192207cc4e8422b2534b34a61592782da06dc0cc5883888a620c2235925a5021b72c91c11f032d64860b88548b1371c14262989a8dbb18d436e8340b23f05cc0b68b4ab23b398495f591b8e260ccc3a359198a160c8c3a3591787be1bbac8ac39b2f99644e08f8994b223178c1c79276b21f052c26e590d87f6226ac85c35132131c14c83d9010ea9) (ReplayFast.packedGroup 6 0x2eb41208351112169269dd885d10b64dbcaacc8cb2ab12eb654d8bc10e321be4120942916812a6e38c9a29053e692454d8bc30e322f045689419171a1be45bc88c126664eec5d64a9b915a1c64d248a97153635ec5e086f916c234165bc88cd24e2232c3db88c12502231c43888c9110a21f41ae81b7324e05b4c75834506ee0ca4195862b0c62090c06b871d1a0a0aac2f885170e5d69265e087193492692c4698785349b558c5a05a4b8e361be4991876f0c6250a45ac5a498e3652cc5e05a478fb654fad22c351299b06eca66953e90ff06ec43f5a298a2665bcabed57d119565be5e086f92d230d443aa56798e3a19742f696909b031974c7796790ea13406a1294fc97831c6438b87131b0234045e0829f1a963404c9ec1bb0a2605ccc9e4d7d8e36144ca684d2b8ee24984c684d05b1de17b410087cd2fe12f0638b87191a021c4c6c08b5f178236146a5871b32dd32f62019a2897831c5c38c8d01115a2f04a0c8cbd16be341499e98e51af93416120855b1a56352c26287c299fb33f468685e71a09690e6878d130bea3402d20c5ed0bca36029b8c71126e168fe30686c8a6e31a4c9b842d185a25ad2a68c1bb29a149feb5a849124fd68f625b9170b4774994b419526b47319fc3b95a3787ce0f1a93dc1bb24f54ce61529338b46b0c9c370542d8cca1b5c366942d28354dc6333860d2ef64fcc2e086c126e21d0aabbd5772bdd68ce97886b2aa3b1c6c32e951cb46305bcd17c179226168b605b82a520124c548da577d87e65df2d15c3270e021cc2d14c68b2619689e3919340b44b1e14a615a23873641dad10d271054a0ddad0fc7732706234aa62c6ff0cba531494b56d3842e5b4abf4c0e52f9e5fa40635a1d8e1e1d82d0dc73d09e21bdad0cd1af20aa13648d25a17a2d245cc26c903e824b1ea40925a15a6f20e6cc655a138bc61712a3bd41d099251dad08c49f0d2a4d12d07c1712d79683644287f2b3f319accfc5a0b87fe226acc1c5a133052ef63a58bbca1870634861413780be04daa93c7092a4d175e39085d6b4131c14a1958bf8cd662faa97c74b2a5d4de63849378b03b1c24c0e58238596608ab03c3f52c0d4e860a393a0ae9700d4ba55a078bc6179c2ee8d90b40b178c2f385dd1b15680e0378622b40319ac36159ff8ab61de2cfec11f2dc967ee25684450892584c205978f2d2d67e625686c68c6b215c42e938726de18d41a359e780ea679acfbc0b7200567d63499696b3e71c5ca4859f18afa52e2a56d4ad327530662f685e7183167be26384c51a4951bea3794c2b3db19bcc3f59e9873667a2cf5c6010b89661e1a59986a8df179ca37528587f64a12cf4c4832f99679e03684ba9b7b19f42f68dbcb3cb1a0424586aeb3c719f4357482587f62092a37d46f276967861c785e3289536f66de93b4b3bf06ec8b959dd8ab64cf2cedc24106814ce632f9338b14b1a0424598a4b3b30d3c1a88b74b3af529c57959d585625f82ce9c6690ecd67461a7834d15c1673e670851119a167361a682dcb3970d3c1a68ae4b3930d3c1a68af09daf19b476b59c78d2a11e2ce2c67f0d5d6706ce08c52accf19943308afea49722cc45887852472492ab32d50b2cce5992bdbc1712f6d6436332990cb383167433199c0b387192422359c18d1a090444d547b8dfa51eacdfc87132e130e624584911871666e3a5999ab2e765cccb259bd8ab2163a2a5c85524c2152acddc2470d2e0ac414c59b981620a6acdbc5ed116d66d615899b38cd243e2c34c17130d166c61e08508b35f091c14d59adb356059c2c959ab8b265fbc2ca59a983163d5abf8c6b10d5e5fc439759a7895a1b221dec6070d220ef42ee59a5895a1652a8cc5592a31668e05b8feea8530d5c5bc816d2851668605b952283e3199c38c81f0a37b143c8de599fafee1b2a17cc11705f1619e9bc84c530cd667612087ecb3371a8ca9759998d3a1772ccbc38f2f99665608f835305bd664e34a8d18b2ff1a44cbf596d8d2260aa3b6c16f32da1db2c48c6ff3121664632e8750aa071674a8194c2b31f0efc1c6598d807e00e4223598b91aa1dbabbfc8132efd52a61fd86af29521152cc4c6690e2a1b52a62d4c5116565fe333997eb2fb0904cbe5987848e5992a2fc6ff28bd66168c684bd25f1660e2d186191e115aae04496aab1ff1a2cc4f55cf8d1a0904ae7589f82da498c3b742d18bea196c38d86ff11ae2354c4f887310e216d41688730b13f17d42ce871b0dfe235c46a887310e263fc9c35881827600b2a9ac1732a6a62043f8989f0a916606be78478b2ff1804361597d8d1e0fec443489182e648f43fa936f10b62334448590588066412cbdc16f03354a2e3bd877d0d3e158a448c7530c526112319c4c7023e1bfc15f817106a622442a486370c664a2c1a359698cda09b2cb3c3a307194b2691c928125916596345876cb293179c3ba54a3aa9a528ca4259478cda09ba2ebc6850bad6276c158856b11360ac4634d638bea358a448c2bf0dfe215c42e885b10721f8c9b784dd05be0d1c3958635112160ae38f850f098a4dd443884e729524a5ac04c3553011600694d9556aa5b4a04a965737845a5cdaaedc59f0841564e07180c2aaff0b2caed554f848e60aaa53c7170cee6522a2dd1db23c21cb48dc53078cd21d82605c16d036e43c20f8d87f03e10ba617486f69803))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9a13cc7130f7e09e46c98d4084f31c4c6c98ce91322069c1a8932511961e1c464881f1b26198438981bb2af2348413c8c6b33d25a5465742799322069c1a8932511961e1c0dd95790e26364c6908a5314ae09e43498719059e1be437286e3065a32bc24f84092fb25e042af847b052264aa196c351264a233493881bb06ea0ddc11288cb0f0e15d45e18487091a1454196524d87364a126c9c991034e198437c99109aef62d44604d6d8a8a1b7caaa4bb382e664a42a247bf8df21c4c0d3899128321efcc798bb3036e2c5a5d9c661036e2eca6aed45527752ececa58b288f7f22b43df4b9186ae4a7a3dfd419034e264433087130df22e443df8b9f15ae2ecc9dd885b11960d5c3a947bf834e2644330859d0e261be405b8d5d0f7e05cc0d54d5da8562d1a3dfc7bf1a270904c824b91962e50ac5c84bcfa6fa621a4c8c7130e2e35744c88bcf1a2605cc263854510ba4dbcc4b955693231c5c3898991115a366269cc1cb21e5336e0dc94d2999b235caa04c87898e0e6c27049918e261c5c68999611ab90a061cd98cb2a4d09e613c87130e2e357414089910cfe5fc2641da2511a5308632d839b252668224c8cd7704f30a043b581a70e26320c13c8661132234346b6952329664c4469987212706331c61088d3265e55045e4499193220a043898279034e198437c924d19b6530c98888c1192a48e49918d07265e55045cf499184f20a0413fc67f343d09e66418281034e167438987171a26364c6b9865b0cfe2644643827f199a100c24593bb10b2216c41488851136236422a99e504f24c8c1d785e3179e66646c649918cb60e6c1ff92650922264213fc71319061c5c6c981a70e3209fc30c8d8d0bca154c91a427f8d360a0438987171b26069c32d8d13098e1b9437196431b2619fc5e794070ee6235c46987d9110a4c2cc2e85430bc618dc13f4c838502069c38987172656320c6898d930cb619fc9938d390e464be42e188d7190e1f64442934d1b1a1a6cbbf8bcf280e61742f185df03f64b8abbfc6e50dc6590a9a6c1a70cb61c4c38b86e50dc64d34b218bcea64f069c38987171906364c689932b0e321564993977f190e5464c58c619246d5dfe26381a70e321c4c37c86e7073617bc28594850a0218641f19210a64f178c2f2954d1b19320e14087132656069c99394c31192230443992392efe62c43b986850cfe320c6c3993326f162c6bbf932b05021c4ca8c98b10d0a19fc6c358b185025fc60d3937f29855dfe14093272a46069ca6188c124721c4cd1c8d32aa471c8ca5953278e261be4140932b1a1a19fc0d386612a4631441ff9327261a341c2948cdaaa471c4c37c82812656069c33086e50dc6590c5948b9f32be4c9c4628d070a531a6c38c87130dce1564a4283c10a525232995c281034e1c4c38b86f92656344c64a866126214cae9958ccd265a234ca67d30b27754cae330994b2706331c68dc8d334710a060d38713299e0a0468d951f195d346ea9194cf0e264cac68d8cf5098e069ca6188c1266615140b78b529a37506468d5523a656346c38994191a814cae14081a7299e198468d871303764cacb4a951f19d23484b2b88c32af1547ec8094c2a72b05cc2a2532b992a595c4609333195e54ac58b4281834e533c3308d1b0b3a1c4c1408d0d115a355c5e493bb08061a3c9ca4281a99e069c340951f016e09041a882a5264a4cac140551f834e533c3308d1b0e261be4a8f994b115a2ecaa8fc713115a2e7aa79c725108d533e38987171a26346c6ae88ad299e501c2018ccd28325a546b98d390a6e06ec286917329e646baa67c7170e26344c0d38d930cb6346c2ce88ad179e501c34194cf199a0904a8f54cfa8325a546b98d3903764d744299578a40317949004d019a024992a51da3328654d8ebf692f781e612ea949d2f731a935de3898d569a534a4c9bc4d1b8e261c5c6cc81a706a24c9446098f91abd2f062f299e2977f1674c8288c92985069ecb788c125021c4c0d3871917820d445ae8d1b32622efa68dc719034e1c4c68d88ad1b05346e38c81a70e2633fc5e08d1b177e34a4469878526c534a6996933b264632ec694932f1aed4d8eab18b5c9a37175c5ae43498dbe0d225cdc35131a24d8cbaa41a78e32069c5e094a317361be468d88c12d21346e94083511a366342a51c1a70e32528c4568d02a98b231c43888c910fa1c7437c86e90ba6625439854a38e32069c6718bc1259b0d442a54d1b82da2c8a54dc6f90dce528a0d3ca9b118248e4ab781a69537069c38d8bc10e321be45bc94b31681069e0d38a9b1a3652e2308c6f90c2260ac3148751918e1d4268dda29053e069c2ad8a9b0d322f0438c8d1b02e654a442b885b3056232c9664d1b9a3660ac4639a4ca59b558c5994bc383760d44a6741a78e322f0c54d81a716c13fcec3792cd3411069e5e086f90dd22de41ae81b7118223343dd927106ee63ac150832306ce1a7410898ad026605b4a1481a7047e66e25e1ca9b17821c6437c8b6116f20d7446088cd250249c4c7583231fe664c45e14ff38dd262c26c0c8591052548a2ebc68d04820d5c7f99562880b011c02285d684ef1a2438e859f098e19742f68d812cf21d4497994c5008a07f428c88c9118e09dc43e8885320a226c41c88710ba21abc20298e92efe5fc25d6c2a125c52a6e5e08a9b0df2) (ReplayFast.packedGroup 6 0x19acb4b86c1053e0ecc24085788c23069c13c85f5016634446ad861119964eec0d3992908ad184613c81a70bea02cc2f38d8b0d36178caa68d371a22115c3088d5aa7b3069c22b866104f2179c2fa85e3016616749ec94812caa34446ad8d71195e232446388c126ea4ccc9dd94d519966814aa683af2b7a34daa40c5e327b2069c22b866104f202cc37c9a1129560a7ca4081c1169552ae67c81c11659520614f81c132962c6a9ecd3d9290252aaa6ac69b0d3a332c6898bcca9a74eec66554b3a34a16b48be54ab834e09e422b85f50166356c33098fb179a2e6c0b88b6ea9034f642f186912d2d501e37286e30cae094c22153d988ae069c13c85e70166355468584c732524f64a068cc4a7b3069c13c85e7016617d46c585e33421208e38f948088af09e405987171a2e115c1d9829f034e17d46cb85e71b221a442f18d611046333c9dd947526664c9c430866b0d8212042b84823aa9a684469d94931915115e059871704f2069c2fa8d970bce364434885e31a2e5a5c64584571046501c6674823aa9a34ec287871f2955115e059871704f2069c2fa8d97095a322c2518ccf1a2e198c24085e31dae645438b80b317a21a3c1fd8279034e4f641d7881b104602dc22b5407834e09e42f385f50bc602cc38b934d1b2e3644348866d0d814f662f385f51b2e36443489a06a69b09e40d386612986232440f99e9053e6454240839b0e2e105438c86e726994d9eca58d24a69b1554906986107560eb4038807527b2071c2cc532781664cac637932b01661c5c64581a7298605cc4609333264d4cae0d3932b0cc209e49a69407053e4d9c34c99ff06a2315cc449754a80f311c9b3d40726ce2302a03c1a729864caa9b3c1a72656198437c9281266605cc9b386370a921b7c1a89496a6cf05cc1a88344a69b4cac0d3934d2a3e311a9a6d32b04f2144c0d39347aafa32ba995c2790e2e314c995829f076664e4636532b8d3267fc6308c6d313a621a993c0b32a523152461c8c329854b7614f92c7876651320dac1b5013e0662949c1570a0549e6287924187366824a4f94d49177179c45d4bad83f62eb28d0d4c31b27230491c96b49afb3be4d044a5d8bea628a508c88506d21ac245ac5fb0442609225ed3bb097a659228dc2113375101638d83510a350ece289829e858321cc9bc40b384f21c6c0d388b50a3609e438d82c10e2e22d4cb5876b14220d9c0598811034e57ec2f18871059e1be4ab7873111a60ca4985925f31160d141a1862b0c6e1b7c2d98549006e0e4c52e8d92816735f413c82c10dce1c5c059829f116a65ac43886f90e36069c2f3872f0a164b9434285d1075e4a5c408877111a6497c8d085010ab265249b2821b0d0a179c38d85d1080a0b3c42a8a5919620eccc458d93868a364c1a151a190aa348a6c9c62b048a07942da4d7d84f21c6c38b877111a6497c45a88551aa5284613c88b532d628446be82790e361c5c6c994631aa5364e43892e504f2069c3749949312a4d926bec279142265ac4388d7d04f21c5c38d88b528c6622c6c94a9b8ab22a6a6c9d279176935f613c871b0df21ba4c1c4a1184f222d4cb588710c6255bc469925f068a1a1413c871b0e2e1be4374816d142260e45b34a118d1a2b6245ac34f0e2e0d4416099611691224e25191a0858309e438d81a70582146c1a882c08a37546c99242c18e2e09e45068a110e36069c38c8713059e1be428d8d0f34865ad432d845b2cb6607c67788d711a6054c1ee822501be21cc92f878f0b6a1f2c44e836911260b041a0451b8e2e09e40598cf70e36069c38c87130cda146c5d0877111aa21c445a8d931a12179c6be82789b271c5c3898719034e09e40598cf70cda146c5d088b50e361dc446a88711d9e178c6bec71b0ed61be4374836725ba1cc245ac71b0ee2235c43e824103f6652445a92c71a1202c405b82a10d22325c25186c5268e11e41fc84093381146e38b82790e36069c28d82111afa342497286853315146e123871704f20ac437186e530321a5c336871b0df21ba414d80b127f61b14ab785e311aa236443887c10e620c8c18e81330a3606ba6bec1fb042265246844c83869e2caa274c2a133f1116e38d96b52b3a51ea1a4c3af2fe502ce0d38d93190635f46c988d90f82234c92f88d510e24dd446b88851052069c38c87130e2e02cc9208d0906921a4434d8d0f3486325c32d99e48693090413c871b0e2e116c2f185df0bba07ec1d788b52fe6325caa68cdd0a2213a427381a50691116e120868d0e2e09e438d86f90e621cbc191845b03f64b1c1b4955719d5116e38b82790a22337437485e1063a0ebc1e08133192e02dc22d856f035949066c988d711aa21c446c87c11afa02cc13a887d04f21dac0d386e932924d940fd83231d6902ce38b887d04f2069c37480b31a1265249b281fb06460c7409981bb0352146e0b68b2a81671c5c5d08a0d142209e438d86f90dd2172cafd81cd0422178c398872f03760cac19183290a361444c568cdd026613fc99781ad2326325c05996d9040d35f66be82789b2755bc13c4d218e2e072c2a99176995f1984b2b4a57acfe67a24c8c5550b1d1efe1e099b1297a562409d93288a2b490442d955a84f309e40d389910cc21c4c37c83510a2a640c6af451593220d440d39325091b2304243d23925020cb63b987710c62)) (q (ReplayFast.packedGroup 6 0x32060598d371b1614a43e7d4d31ab508160d38101304a075c13c88b5059e08143e792a32b312a9e0d3866102021be446488730b6609e4463887111824ccc14280b30e3a1cbc2698aa70c5e19f42ea8d5a954f1be40d38279118e21c408088c910e6198438e85b30e5e146428582f5053e0e6494b88c12666221443e828501661b9c2e883af154e1abc69b85011ab61564a694aa784f21c7408088c910fa17441d785d3118e21c437c872f0a16069c4399365116a609446087bb01660b3c373974b01a6037c06e92f31a6e141409981ac9187069c33081010df2232443985b3073260944638871110a21f422b8285016609e41678c85264e320438e867d26021cbc35886af042e146406f974a85eb1c74a37428585ea0a1408080b304f2069c37c86e72986232446388c110e621f4438933326f24a5c9938c6f18c6320426393bb0e3a310ca37872f053e142c2ac8501075e557c2e845d582e6152217ac285020202cc0d3871719164de443693331ac261bc0b78b74850b040405981a70e2e1be41428d610cc23fcc0598717050a358417a86550c9619ac0808279034e1be41c785d505f212b4a0386c68bab0e3c6b0834b264a232c3c392dd0caa19ac2568aa6850b0bd432a866b0202069c38b86f9050a230c7c984ad0baa42041c78aa7887e2a9c22145d581661c5c2ea8ccea10319847f9d5b929853e4e2b38bd18aa648ca461c28505ea1954325977f093e19ac38c86e50dc6230c36383e333010a167c98bd1093e0bd432a866b020202cc13c81a70df21b9437182850cc20be4a61938311922304459887326664a5c2d99529071e110cb2291eb0ab205bc59e42859f262f4424f84c705ea1954325866b020202cc13c87170dca1b8c7f996970d8e346411d85591a76143c38f92971162203427383af08f20a14bf44ff381661c5c6bec4c71afa09e27c9c4c70e2e0bd40598279034e1be46658d7d0bab02cc38b864b0cd612b43638f930baa533c3ea4f938cd612b432586c70caa3e4c42c93ba9f2712b43358101034e1be443985b3071e501a665c66132952f4605981a70e2e332c66742f58166069c37286e32fb22f4417a8cb31997530c4609333310d0bd60d38bd101660bd40bc94c311824ccc9dd8b4b06ae05b488a4bd182f21c5c0598d6105ea05ccc6691148bab0a8431582b12a0a2f4224cc4c719950be61d9829f0cc2595c46488c710e620e44389825276a1cdc0ef86d706460be426e42f58e2e1b9437197d9016612646678101034e1be46b084c705ee216443985d5071e0bd26bec29f0766332ea1f8b748bab0d2c2d985798c56623a17ac7170166126437286e32fb2333c17b885d0f72215c4388d6105ea2dd40b7857909b205e489142f7a776358217ac499020202cc13c87170df24a5c3978d3b01661c5c55e8ac105ee0bd433582790dd21b94371871d1b221a4466586568af335841a5819716e9126617b834b0dca1b8cbec866b020202cc13c81a70df2198499288c9118e2304465887310e24ccc3db85b3071e15e425685d50932195c22186910d2e026caec8cc50e3a1cbc26c8d7d19662edc05b8f949afb4eeccbd8b1a8bab298c6ae89e489333fcc216840b0af21be40d3827901660404330834b264a232443985b3095a15b41cc9825006a231c438929711824ccc43e82f705ea1b9437197d90d4e1ba43738d7d0e5e1cc4285851909b222d42ea8cb314ce34946658d5509321a1c28294c502760c5c0ee93088bab1be40d38279020219841a59325119221cc2d986e50dc65f646be88c710e21cbc26983f92d0912661d78cc5078a17542e8807107d2011434393f51f263cac84080cd09313fce37c81a7020219ac330834b264a232443985b3071e15e4256856d0dca1b8cbec86a71dc610fc0d3866102021be41a59325119221cc2d9838f08925764463887105ee105413c8d7d0cc216cc1cc9825006a1cbc398851909b222d483e8f8f0082034c9cf4d7d8c9209e408081a706964c944638871252e2304999866105ee0bd405986e90dae1c7466298f71afa0fe46528cb330461524984816b325935f632498f70df21ba49b38ccbb0464c240bc992c998b33149dd8d548af3040413c81a706964c94463887107660a7c9da86d70e3a198437286e32fb202cc665866b0d22069c13c834b264a232443981010df2231c43887370cc216cc1c788cb0f0e1c5c2a98d7d0d8e12042bc4d7d84ba112435f923499973314b3b8d5498e710943604579afa615e2553c64b0cd60974bfa48c3b17e15d612e93ca88af35f49bc410181661be40d3827908ae332c2ba8101264e536c1ff94c311824ccc46147298f02027c3c141018bf6179c2fc82cf19022aac5538d0b0736131c3309a091fe623244638c7310e6207c41c87292faa108c64384db020203640a6940a9997069c13c85e7016635546658575264e115c2f180b304f2069c9a6954d24f234929a6cccb08ae15d499380b3269a32ca665c0b319d9184636086c301e612e22bac1a708ae198413c85e70bc602cc9ec86110aea33b46aa86911996595a461c54702de2cb22bac1a704f202cc2f1845727b21844a4085e71a161a4433596970d8233e424088c30ae9520630881a708ae09e42f380b329021a543488697198a2f1c5dfc66104822efaa40c2790bc64f643088457034e530c665c8cb0f0e) (q (ReplayFast.packedGroup 6 0x1dfc37c8ccb1712328413b8c9e8f5f029413c81bd04220a7c3be855b115a41243bf81a70b3a1c5c5d38d231a6a328c1bcc65b0a3108461bc82110f5e09e40de80a5034e1ef417a937b1a391ef638b8d228f5f09e40de8513034e1c5c3d787bd1aa61c742f3888f27691ef63d780a52f0209e40de85130ada1c4c38b86e90fba4d245da8cb1016e06ec3de80c701c65d8c8af47bd9fd653bc7e247af834e1ebc13c47bb873217e42d94211834e09e410887af837a32bc46587870a265132227c69326890846052836506f21ebc2258279037a144c2b680a5034e1c4c38b8bb504821a3c05b81bb089e31b432987770422356433587bb284e4c5436347bba00653bc7e742118a2617d410847af814a0de438b8cb12d2a348a1bcc1bd327a09e20dec379034e547c0de448982e635b20dec489037a1c5c0dd8179163e072c0b6855321e114a60e599de891333840dec1bd04f20de43d781a70cc202942ce83512eaa232446087d9091222b45cb8ce7048265f43498c4709d25412244c8c9110a06f413c8379034e60b45cb827906f2232444281a70bea19843d786810d620a840de80a506ca091ca62984b19c906f605288ad0f5e09e41bc81a7014a0b3c20186610b3a0d44baa88c91182344c99981bd173a67749ae8b94837b167433083512eaa23246898951129a232c3db888510e6100c2fa86810366609435886af11362e040ef82a105520a9c2948489047e19e413692a301361e3456481bd2b811ebe3d780a52832323a3d7c173034e0de433082790df20d44baa949711821b7c395d3332502630a2b0d4b9316114660b984031a261fcc42c83be86f31c5c28c8ba104820de4052856133ba33ac66e941902e656fc64b988f0806101c2eac54906da45322b0c7170a322e840d387190e26343cd21865b30ba320c9e04519915a02921bcc717014a0de428c931d192d14661bc8717014a1464a208ba08a3333dc67585178376101a227c59d0cc620949f643798e2e33dc0528ceb06f2157c64b81bb080e22b45d0440782e6100c94c87bd2616497c1dfc5490dbe4d421bcc71719d609e467b8cdd2b7e1444a1f8b2a85f31c7c1da868711750bde0dd91768167069c2fa86f90fd1029605280b30e2e345c0d38b2d06ba4c944608285a5024ccc9b08cec83671a0452e41ad816e36049dd41958cc6295c9bc41018cda54c2052c101016609e40d3859d0e2e0b3c37c8285035a365c55f8abb0cb6358405285170a320654340840305ee21644398885113616d435886af0a52087c1df41958e2e06b40598279014a143c69d85190a2e142c17c856d034e0a146cb865b15762afc08086f90dce333c2ac94850a0236441d7871d0cfa174443c92e510fa21bc44c88b9317616d435886af26ca088406f985a814b0be42b680b3035a1c5c6b084c715762afc1428d97020209e40d382cf0df22dd40b7943919160de46678195014a22e494b947b1a761c74a8c8d90814b196c2ce88730b6616d41cc80a4832b131c317867d0a92364442b951910e24a5c69d40a5910a05bc26386b10d5e087c06f8495105e20b43e486ef0f3214a40d9811d11361374203883f014a1ee40ca43799ac2131c32d8abb157e1674167868108064eec1bc885910ae1cdc4398885113620e42d985b50d621abc29484d3073208841dfc48f2b590de6459930b05ed0be605981ad0e2e35f46b042118cb66794245941f113d075e0dc929729d255e20d6c1a729860a1408080b304f2231c46088cb10e24ccc3c39297154e06b464092c71ae106b613c81d70db21b5c55381a702021be44638871252e23049998285035a084417c834b0c62069c33086f90fd90846340955f01660efa0d6c2791192221408081a70cc20de435886af01be21ccc12821f03ae1b5c55386f90b660e6401a88c710e24a5c46087bb266620e4059859d059e134c2ea97a30f061e3c3d787cd0f9614a44438403089e084439584dd06de06ac0d680fb0269084613c8101050a02cc38c87130df21ba439b84d9089608446624529843e2272108c6b1043e0844c2e8bb6842309d4c1f98ad0422081c730904c86f309e40eb86d7154e04044638871252e232c3c388391192221443982850166069c37c84d3040a2aac51d89e706f214a41d942058cc21ac435780df304a087c2d98399006a115c377882f092a144c102873689a71464c878736877f34940598d550a5232ca1bcc0b30e321c4c0238aab1476279c1e0954d0d36486ca4642058cc21ac435780df304a087c2d98399006a115c377882f092a0dbc2b941d7954e230c0d3866102021be446488730b660e64c12803504f2231c4389297110a230422b80b3059e1cbc39893b50766146426988b52a06075c1df820525e61abc06f8379092a15844178a3b0ddd158624a8561105e546455586ee86f31cbc28c933306f217569dd8a6486f31abc06f803506f1158624a89e70ac10efe13c88c710e21be4080872f07662a9c94b88c126660a140598d371b162a6c3e74205850a232443981a70cc2040437c85b3154e09e446388710e621cbc2699503040a0c8c26c83b30a16230cc1281df252e23049998c810d060a1405986e9077e34c45d498ad04225d7c82843bf8d0619ec2ea80b30dce14a42048559093a2ab45548bc708ea11ec2819827077e02fcc4045d58d0218bc05985d51965) (ReplayFast.packedGroup 6 0x44ea4fac29f13e92e3e38493790ea627125c5c6730c065faa5c4c3510ead2daeabf86f696a71324a644abf8c2a185c03c4aaba00a435c0d19176954f1becb3c4a9ba4564874228900894bb4c2c3c2941b0da250ca52bc695009e0124204931e94771c749534a118d165aca4f3c69931ed256e387944692af50248bd495188064c324a6c94b0df6197433f871b2d6a571450888d6929719746c99754918718142ee48bb8096013c28448b985961bda45ac4e521b122ce057866d011522660a08143202d223e027979e906f1954321998c902b355c5b588371b2a2054469930b02e2223a41bc83716d605c41a798d10fea216c447d5291a1921beb60800290cb473c83084d923b120de4568bc88fdb0d64c91445d9a1a355c22e817316d60d3ca4495288eff0d3c2a5445d9b2a075c6ab845d06ca2f24a0c8cc7106e101a2eac407080609040b985d5311d1c5e346871688bb1dac3f6885910522194699877f198e22b43bd937b179219ec6c38d57076a02dc201845c90cb156c3be4837836e2daa416c18d1ec920960d08fee902b1dcc3b89323265a1a343918d87198e2f249978d328c6318c43b747ed8fda05cc6ab47ed9b2a1df42ad877f1a66355c9678cc683af075c6a047e9a6464bfc3ba47dd85c21f7c94096ba8f9f1f8ccb847cd8582235a3e5c3e5078d0d7e392835e8f931314391862c8daf1a64ac341d796a605c436b885b03ad1f0e1a9817129b11ef6120950522ba48f23ddc55f28811ebe3a988c91182649468947978b3a198498b93248ea3168c2d0861e8e331324a9a4717a0661c5c36995cc8e2f1dbc36690328e2719743a946d78dae35cc38994a718211c4e3fa8b531a820afcbdb46d796a6232cab18cf48ac3167433183fb0f2d13a642d88d910ba4dbc19644e78bc2177c1c39816877343141c9c1a31fcd0de6999923925f90d7e34392e085f31c3408f82e085eb19941af4279811200b2108d4cb0a8d075ea948cf4837b1b7c36b86d106a2069ebfb999f300e1d4a07ec0a5007a00ec17f40b3aa4a029616786f9034e09e405981bd0e3e131428781d7014a1984a6195031192231c460887310724dd443893330f76136c26e87330e5e0e4c07e814b0bce4eec26284e72a520ee40b78814814b075c13c81bd0166143c262871f014a069c38c87170df2084417a85e30bea414c34c85df03f652b4c15880d0fae1fc442b88b10e6622b45e5824102e648f42a483690c5e4b8a17ac1bd04f202cc38f86f90a1e1cbc459930b03ae13149ca4211814a1a4c0eb8279037a02cc28784c50e26069c38b86f90dca4cf482494930422506417a8c4104ee0de217ac0a50dca1be438b871304f202cc0de81d70d264cf482482110a1e131438f96970bc61cbc459930b106e0bd41fc854285eb1a4ccfc84ad0cd61be4a03838f09b5084628784e30e3e0a7c29b8563245e153c3359a112796102424f85e32b5e1cbc23c88b1075e2034ade41d7814a075c34c821104f206f4059871705ea32c4b45829f305621942748b4885eb02940eb8279037a02cc0d38699311232ba0ebc279037a02cc28781a70e2e0be414f81d7268e354a0ebc0b305f209e40de829f034e1c5c2f382f503ae2d2217cc211014a1c5c17c8561283232c22b0c27901661c7c37c81bd0a1e069c2f3872f11661e14aa242f9a83232aa108c279037a02cc28784c50e3e02940d386f90ac21ebc14f82f924821d449ba887109ce1cbca3d83af0bc664ec10899f51a9d1d462b081a70cc21be43a847af8a1e4d1a2b0c5610e2e4f346904561814a158437c81a704f206f4059850f05f21c5c6a9996d0fae209c824869306ca2ed4120868f016e541414182a103f667e42f08c6d075e51222b0c6f9034e09e40de80b30a1e0be4262871f0e2e35642fa865b28f622e44588885101a354c27383af039a61745da44e9837255e21bcc717264e31fa13bc6872f5d0846052932b18cd08167f190c10346453a059c1bd014a09e40d386f904220a7c13b836506f208140598ccb174a256c4ab855b29722ebc6828acc81670de40de8205034e1be466580b304f20de40de8211053e069c33080a50df213a4cee942b168913a6059827906f206f4108829f040a02940d3868f0b3a347c12083510d2602dc99288c90fb264349e184e918ad02ce102868f04f202cc1bc44d3808a5b4a102c279037a084414f8277014a0d941bc8205034e198437c9419171250ac5854205834e198405286f933ba50641028b8f28562c52102c0a5037a67fc33d941904f2069c37c85f5040a1fa45c542058bea131ca6192f31192231c46582a510e6221441c88710f0e252c269820486f31584052827706ca09e40de8211053e069c38b87af06f2348c0528279034e1c5c2ad99dd297236242fa87bc86f316743e1855b33ba52e46c4837917891ebea0c8ca32d0e330a2b0c0a504ee0d9413c81bd04220a7c0d387190e261c5c2e585e728321ebc2b08ca302e6677430c8179226915863e1855b33ba15823e1c4c7174e09043e147af84f206f4108829f034e179c052827706ca1c5c3d78d230f7b02940d3871733ba35645da865b054a617412092ed2a091ebe05294190e2e32c213bc0a504f206f4108829f2092069c38c87130efa4dec2ad861904ee34742f391f484ef069c3d780a504f206f4108829f0efa156c9bd88ad2092)))) (q (q (ReplayFast.packedGroup 6 0x2ab664083f5155934a61f7861e955b193431e84431dda36ec76a837f1ad528f623e864f0c7a09b415883671d9927a63308d2886ff0dfc6fa49998632193c31e970f278d25b618c83330bd211f4322864d0de218f42d1873f1aae1afc0258049009e2664556896d08f21414bab89e9147a633c3f94d6d86320ccc31e864f2e464f1a6b5c41b18a9355e19b96509a835c3c175826e9a63058cc264d238c9e18f4136488183f209b218cc88106325b3a66bcdf91b86068c7094cc78462084a1b4ce0d033e38ca18cc36918460c6437286f305f64a243f58af318620d747614a99a762377218cc47d06d20c62440c8811846055cc264881910211f432286f30c7a1b1c0788a99184e0c7254cc63d0c8a1b0c36383f30b42168c3728a99046205943a2861e953319142d0863d0b461b1c36183f301e208c4b28861e86d311f41b495cb1242359a1b4c47d0de60da411982b126323ad21b4ccd7153217a423e8369046e331c69143699d563a641b48ebe99af096454c85e908fa07cc6638d4103e60964322863d0ea20fcc3634cc79ace61643a84a99953211f43728743007a2204322863d0dca185430b800f0d8e01e49ea8c229533304454c8c258b1a597a608c6e50e892a6623e86e50e861afcb6745e98dca178c54c87430bd12aa601e82332731213e72d85ad1cf917a62f1847d1ace17a46638d57109e16842f4847d1532360c608872d15523a82608c47d1d722aa612c8318909f16842f4847d0bc62a64611815b109e2aa415c93929553191431e83f10d81213e15b847c8bd311f46b582b70b4617a46c7847d0bc62a645548d6b198e2204611884f0c8a18f43608d312e0a03cc0aa97a0909f168c2d0825919ae3b0a2f4ca991ad6308c2d18aa9198e1c0c330888108fa1a9c37985a10dca17a46b6856d1ae6213cae5825904b608cc17e810302aa4bec4fe807b18220d746d58eb7264a559c20d97b8909f2a646b58c2308fa213c6124d73953235ac611847d03be213c0ef8c258b46168461282b918224a240db8c272da1213e61186f30dca614218cc6f305620adc12e9319109e0c626b6c5e703ae2a646b58c231ada06ec0ab8e569adb04249e44d6b9ad611f2554caa90bce2ae26b5c5e31acf18f432286c29533178c23e86450c7a2a643614d2d837656aa54ccd2d198e2a6423e85e30c7a19143608d6b1ace3b0a6b5c2591ce216b40e18ed49acf16842d18cd786ba304254cc47d0bc618f432286c10b42168c6bd8a991dc2173c743830b1d992a662d08a9d153203cc11c86f30dd6168c37283e527264e2466b94049aaf16841ae8b609a5b0a841918cc708fa18f41998d570b6234b26abc5a113322a741ad8d3b9e224c92696c47d0bc6191431e86c1274e03cc83f4cc78bc611f432285a10c7a168c3728d8515822af46c885e71b321b04361907b0e864e9c0798e8898471bcc2d185a7063622a4aea4a7d9c8a38e2427c64f0c7a566c136449387ea58ea23eccc70b42168c6b68a7d0ada308c30c96c728d61cfc39383332e460f341f983e907de39946968e711dee3bb47708ed5008e50446fa814d09b24ea45fe884b109e078c4048889092611f2696cc231ada16842d1946b07de1864199873f2d8e16846818ef71daa1364b6a4c239ada308c53e8cc70dca34b43a08d891e1134b619a86450c9a1bcc37585a10b461b9454c8a9d1af63c249fb85330a562a54a028d2d1dc2173c1da8e87197e4c6425280bd08f1308e6ab8cc6982b378c26c8e8e94fb35b42d085a318461864a35873f1b0e0fcc6b98d6d0b46168461186192e4651ac1f78e6507d20f3419987271b0e1cfc2f18cc71ace29f46b58c150cb619f477b8e711dc2078c0068d752bfe232444286b1055234ec0018e569a770544bd68ecd09ca0c347074c23998e16842d18c231ace5c1c6b54c239ada331c7848d3b27ee331c2d185a11b1235ec69d8333183e2a7454c97231ce2142c0068d852bfe1c1c4638839184641fc2978d2d2de21314c4d82d309b9308e2d08c232b4e395a6c4cd3b2e4639c42d696eb1da935ce00197109adb16842d186e51ada1864b638d731b0e1d141fa8d8911db073c4764d898b46168430c86e50e8a5b3c2c18f029b0f16842d18d8180e201bc30e4d7d8b421694bc74d738b4616846b686190dca33d26b6ccc70dca1d0c6abd9831a77168c69d4d41adda395269dcd3b0bea17946c74d3b8b42168cc248d829a6b1ab474e4d3381d25f0a698c6f30dca0bfc2d085a31e1239c47578df505b23092691ce8d2e0534167618eaf06d6395a663ccc71a4630ac2d08d7f0b46362c1998d049a470b3c6638b6f036e395c61192b09a4316240e54cc78b42168c3728cc70c325b1c6908744998f16846bf85a31b161b946634d2187ea1874476806f038d347632685a10c7a16941f584450755344e330814901aa1bbc4448f370f361ea469480a11a1b0014b164d05902a179ccc14cf58e8a0fd4a0a4ccf82165caa663c743102a179c7844cc587ea1872661d763195f0fc425f4ca1b22624fa641d5491a2132061f98750984b30bc60f85e7184930465b98b610bce2da25e4c52b2ad12f1e6188b75023e345a5e2c6430c961b0a5dacb6916e617b45b74baf8c42581c1f9859697530fc49c74ba78cba4c425d2c29f03ad2e868bb922f0ade48a25cac03b007200f48258f59031a) (q (ReplayFast.packedGroup 6 0x3b5477e8d6b0b42169449383ab07c601d420a95e72e5201fc0c180a30f3639a4b008edb0ade3b62734ce6904525c9a76ec4b11b0d373e11e92ea9b17028cbd4807f1b9e362c714422f8c8a193c2d185a7045e084c959830b01e652726d2cda51cd636a2734c22904463a947358e689c5738ac0c08dee9d7f38ac0c28eba9d73021c15880c09b4f036c06a8da69cff05440a18e069cab011c0228e7e9ca305440a78ea69c7f0374b924e2f8a96339a6f8c6f30b46169c1098293063535a677a97311dbd330620a83aa99370a243798320816302c464d8e56994708f495b4c9b9daa375c728963e88fb35a40eb445d8c8a168431e85a30c3211f436341c38d825b32058ced50c8a16842d185a508ba02c422592c10386249c1d5978f2dd60fac6518c9b2d2e4fdc5344ca39dd6114476f43a7955a28a20e1c5a308964b047238451198102c622e83a71daa070c2d085a51daa5e3c05886450c9a3b3423c8edf0c8a168431e85a3194535f62d083e31db10e9e22e80b11daa191432685a10c7a168c1d783a71afa070c23c8eeb19472c4c6518b109a3b16842d283ab1dce105421d97a91b6132ee2d085a3197533060e18e4899771afca0a43a7875e117405886450c9a120423c83a71daa5bac1d785a10b4a3304bc78cba9983392c1d786f11bf614142728b0a9977168c58985a116221b9472a8d570bce2c5c1878746874f19341d786450162120423c845d1daa32ec77e86450de216842d296eb087635f41d3800d16324cc42bf85010ef24fdc5868b0b05de2d4c58b4cbb9daa117432683af0c8a02c4240847919763304b75979b0de2140475c8e0b16153306326863d088a57aa65dced5075e193432280b1090211e447f803f27fa32ec05886f10dca23fc379803f0dd6500c0ab85a10b4a249cbc796eb161201c468e974f0a022c2c779850f0e822c5a65dc3af0de25bac08185051616382c65d857f2662249a65dcef109ca3822651c5e50d822c5224bc0e91975117676a8ca308ba125cb7b8e4c8bd31984381888c892f384c02080b10c8a19342d085a50dca368c01885e9019a062cb758e4d1c82392c6b58ecd155245ac72484791c8e0eacbc78e3f0e8e114420a8e5502a61cb424b445d994602c476a86450c9a330475f96eb1ad63b3423c8edd1be2249c7308e2f0ada15fc7058d7308b938be0388de69a6b3c2469a8eec9be33b5475f8e2f2f3637c40c38db69dbb3b34b7586f12f361402766c5a107c538be76a8ebf124e01c403a974f1c5d33066608ed49ca301d44934cc181d2615c4934cbb82ca071a651ccbb1ca2328c76a8cc11df5328e76a8ca31d7f34744934ca381623b54322864d0b4635ac23d92c1194635ce77484511db9328e76a96eb0b464b0437885011d72382c22e856d1937168476a85a526620ea222eced51ad65bac64d8d7319460d7422e4eb982ae558222ec6450b4218f42d18c9d193e328c33087030ea6232443985b30bc617942f386c127ee1172728ccbb1ca133062d085a5011210eca78978a84f3012c085827899773b5472b892700e201d4ba78efc892f16842d18cc1197617942f584969d6f0414493807502553a863788e8f8096013c2824e8d8092544a744c4350aad35a62d085a31ad13a06a7b81d09b1701246c547cb8b4616943e542798b4e169401c8278851308b414493189cfb198cb404e6588960eda72dc28b28e5391637986e504b20bf4ae54df9819e036c6e44c81846232026e0c5e70bca20526c7cd8f033e06846e04dab8d624bc43894cf58b42168c3728cf50e85365603981c69b23038cbe14d8f9bf606946e24d8b8076169c2d2808f020a00b26c4c17329f5210e0b288429b0b06346d24d7b86a60d545ba4d738b42169437294910755359e6b38ed89aaf355c7234d6d9ada0f841ef8ee49adb56c477a4d6b8b421694b854d679dd6173c7404d579c76173c72a4aad955a3c2260ac6610e065ee4a614ac189ca5eb2556ce870b9e3b82554c2ed2de92a667848ed50b5a39c253eca7d1ca927a638489e8947b305474a49999bea23cc71a42ef801a0bba4b6ce61184517a654c818d0306376a2e6c23d190111f611d875086330c9c9e242ef85de17a478442ef85de25b418c85a10b4608f430f8a3d07ea2ab41bf8d1685df25b456082ef063211f4322863d1332355c07585cc933325b418c833318625c8c17785e908fa191431e8aa92b2e266475f4aa992da0c641998c31066e0cd417785e908fa191431e8aa928ca097401086c51a5203b4bb44d2980e212ac0574aa9869a3afa4b6c31908fa17a44b6972d155208f4556d5b533b23b0a554c6450c7a2aa411c86c2955356d4cec8ebe947b16842d1823d1a51266612e86c292db25b44cc82ef08fa09746b3499985de17a423e86450de618f43728ebf06b60d74579830104b61b0a4b6c319047a0bbc23e86450c7a25b44cc8c8104ba1b1a4ccc96d06320ccc1b1496d86320bbc23e8999147a03ac158896c947b0c64b91864f0c7a09aa4ccc23d0c8a1bcc31e86e5037e3204180825b0d8d0bbe18c85a31ada26641978a3d05de2aa4bc98aac95532aa418c8999147a0bac2f483511d7d2ab62d085a3155a187a554c3191ada266451e82eb08fa04042f485a31ad65e4c5544d6b86ce3b2a554c3191ada26641978a3d08fa0bac31e864f04de0cc45608aa905de) (ReplayFast.packedGroup 6 0xedc22383690f96000c7488e0101ae3a5427280b11c7a032c6f380d7019a37240658001071e378c51e8b1d030e027c70d97590896510a001cc23073e36ec06680b10196002414480031b8900266118447027e0edc1b487cb073e02c4028805500a6032c00084950006392c71d8d571c8e0dec27283bb0f62205c0049748892b308c1cf80b10196000c6fd43698de20da42824447873e36ec06b80d90162032c7248e930006308a1dbc39f01964f6c0588e56873f36ec058839f076e16342c38e4c876f0364776439f9b760364378839f0a0a140c2ac82031dd90e7e6dd80b1073e0edc22385fd092a37ec2c58e088bfb392c2c58ef0888f00041c7864d0c7a111c2c58e56892b15b406b80cd0162014402a80010b42168c20b8dc51c7a391c09f828906f613946ab83bb18b6349c409839b1092147a20bc58b1df90ede6dd80d901623924773857f1dd10e7e6dd80cd01b2168c2d287cb079637342388ee886d30f94b8a410182ba5d3a058c0d5020202c40678d9b2bd236b414597711b6d040605880dd0196040471f80872b523b1a10ad6370f8904060678dd7010e02c408093528407168c2d297c48203021c23580b10196040209fc3f319750406060828b1d9103fe1bd83b68163036c6fc8da701ba3a4c1b88e9681471e643d28d0d014501ee1e8888880033b54b758ed50b421694bc78ed51dfa16842d28ed30001001e1cf825b27450006000807b043a105c05880ff0162001c000807b0446105c10a8227027e040474182591b0a377a09fc64f0c7a350472e41018b46169c109830b1cc60964b91810114d103fe09f839f1bfe067c70c81a31b8e03fc73d413f861e0c3473d407b8002105c058864f0c7a01ecb8782eb0bfa09bc765830d1c1a0da40d18dd501ff039472d407ba7460c2c76540078002105c0588e6b02be4e8caf3830f06d239ac9d1830f044637f40cf8e168003105c0588001000e057caf38e29033e3984703400780023bcc76d84170e8e02c476a8efd1ad63b9406e8ef51ada16842d2971d1bda00ccb00878d0f361e941d58415087612546d940019daa3bf46b580b10d5602c400084171daa3bf46b58d6d1de61d1c03d81510b42169407f80330f1a01643cc87a510320eac76a8efd1ad63bcc058856f1db204fc2b68151007e1bc420a843b1b6206346be80a32f5200140038dcd2c5a0124667850d0a0a39942b140ff816200042b784171daa3bf46b58d6d1de61d1c0a883230b42169407f8ed302be0eac6f888511b6210543c687991105000676a85a10b4a330476a8efd1ad602c43558efd1daa35ac6b6841700f63bcc000874701620544191896d145e21446dd878d00b21e644198883040637a4b158e24840735ac6068e6b02be249c6f895e700e201dc24d84511c2e370c35386ad1c360a2415d8e1904ea080a606c44b1bd6376c24d84510d5a36fca228de2945f5bdc76a496d9dfa3b546b58d6d082e3bcc3a380b102a216842d280330f1a1e643d284951da636ea24ac41701623b54372818d0146001409082cf124e1d0497740018e8e02c40a883231daa35ac01f85a10b4a249c1d5806300ea10ecaf488510f1a01643cc8833092a3b646d888831be2389c0c680a32f5200046e684e5199e3812441c1832f0521460198035006236946ce47479caa0c3c70146ab819638fcaf480872f1501ee76a85a107c602c476a8efd1ad63bac06e8c0d02a235b42d085a51dbe011c2fe8db9006221443c680590f3220cc49383ab00e2105405197a9092a01ecaf98dd48bfb3b54b7b8efc882f3b5477e85a10b4a220c35584171da636e220bced51dfa220c35586e50e8e02c47288d6b1ada16842d283ab07c6105421d8daf1b6636c46d480470e5a15bc06e81d70a9a25b47308d9d006634bc20b85fc92db36bc0238db30de214146cf84e5145e5eb2441c64f0de618f42d185a71106089c1148223043a3a2c72f8e7704b2391473092b491073aac11282211d3239bc4b68e448d5702c47288ed51dfa35ac6b686ab10a202c406a8ed50b4216941d583e3082a3b7c0238f3690a302c476a818d030637cc75b8e328d5702c476a86ab10a206340c18de51d6e3872428ced51dfa35ac35580b101aa39446b68ecd1a3a3a8a355c8510162035401886e50e8e394476a8efd1ad635b42d085a51ace1aac6f6892707560f8c03a84151db6579cb008e290f36060c6c546ab816203540188ed50b421cb4697818303220f8c0eb8d6b0b42169449383ab00ea10542a68df10bfa011c7018e611bd117f62d085a300b24e5c4198883093612543558d490bfa35446c6981d32953526d2085e50e0a35746a44df19bd6579c7134d2f9daa35ac322863d1a5d359e05886e50e8e3b5477e8d6b0c8a18f40c68d2f8d8229a2428c0b11ca23b5477e8d6b1ada16846068e6901fe21447538d2f07c63b6a697c2290162063406a8ed51a3b011c2d085a50756105479b485181623b5477e8d6b181a39a407f818d027e15b406a80310dca1d1c7288d6d007e1bc42d1856f1d4a1cb41148d7d1de63b6402396010f1a01643cd87a510a23c442868d1d124e37340318077199e37c42828d671a5d3c46322864d2bde148c70284e30096333c23c85629de73b3476a4d7d8162063476a8efd1ad60354b948d7d00fe00c42d085a52c021e6c66080a29cd302c406a80311ca2))) (q (ReplayFast.packedGroup 6 0xfc33885c88913276c40c8d2f0e1216a4169848900ce019401d8039007a00fc034806b048e200c3198987156219dc2ec892d04da0d2c15f811f0f92412c83b906d211a28ac1cd85ad050e0a344de908f2c76071cbe484f31232685a319c247091200e401e867f0c660c8c50784893472289c46b88d310e622143c287b0941f19dc2ec826d06960a849c687728c67122450786331129283e32d8489048e206401c803d141e354435882a104da19e44e2937910da4ccc9328a5a8f63196c1238819091200e401e8d510d621ec45c74a0f848e0b4c2448039007a19dc13694170542178c35849db9a5e530c40188c12472122450793231b4a2a7c99789da9b4b68e424449db90321c245278ccb13b51ac633f86b09b3f19a4d0e4d6792fa4eec4b84d2f85a634bc44189829a5f12246b38d2f0cfe247c3b98d9d91a6497cb5d4d6785a6220e01e803f110535462f185e51aa1289e16987d3069a263a507c489118248e49918a0f34720b4c9658489267628aa507c489144e200cd138a9e903320645078d6705a61f4c4ba87070912200c5038d9b8cfe19749bf87529acf0b4c3e9835512e920662448039007a359c6cd89a10cc6091c401867704da281c150867f0ee6235c44286b10bc6179440c4d9b93e21d2c244800d0bb2590c1a58903139613a4d074d678e8e27ea270c6050e81135e33385c485a736742708d9b00d201ac4018d6705a619e433989bd1a5e188c22b85e72bf62a7a169c8031ace122427082471b3a366c37d871b00d201ac9de834b05a634bc3119325118248e4afd9323153d0b4e033803b007a00fc03485c529c2178c19e8987064e416c3988ead237e45fc16984d69acf091c24484e11b3619fc32e8d67277a0d2cb1a4d67900612242708d9b00d201ac3398623234212242708d9b1ace25326cecd9b09c2122401e803f1006281c4a685e30bea63b44fd4d9b89c2282c3828039007a091c40188150cba366cd04875313820d2cb524d9b90062054244896d918218ce91c9a3889c300e401e84e112da18cc50589c1048e5a9452a834b06c224c4263898b02e2352615f8bfa8c6725b43a384e11a92366c24484d50c65366e3a38489007200f44c1896f048e200c33c826d130e0a84b2d4d499b1a25b62708489007200f401f8ab7138a091c401867904da2ac4150896d131e5384b2d8a9292db2adc507806700d20b3c4b64ba5a472284240bc5fd12dd13865d284e114161d1c319c9fb0dfa122438d88170ee22354438873126ca178c40c44e18e8e12246c68d9b0e361bfc270806900d636346cd8747007600fc319897d148a047c1cd88031a92188c83a463389121c6c3a38d9d0c66260a6ced26510ae20e442c88730dfe0e6c331945f0b66321c2f1811f2bf62612270c06700ca01a4035891f122207142ce839b098e4994d1d885710724e1c16984e09b371d1c547898b14aa1c241cd84c724ca215c41c84e1023e24c26c6c3610bf9362e143831c974b2e9455b8a0f1b1a143c51b8d8b0a1600ec01f920e9b1b283c55b86ff09121c6c01e803f10062ac4b5a845b11aa2a4c438867334261cba5d2c489156e283c5d283b324fe200c5584d8b89122adc38d8a0f0ab2278452d868b0b8536164c185f5130d35f61ad86ca9adb010ca274d6ba4aa491c50849db9006276a6b3c5ed2bf62a026a8d5fb1545352652785f5148935062ce938a9a5f200c54347b185421ec2693c6590cc21974c3f8a869a3b40dc7a7818721dd34360d290b0913315ec3bc42f1807600e401790eb1f4e3ccc8488899019a0bc2667cfcf216633060d290f6997706ec8a74c9b86a26722606d0e72b06429a48cc1bb036e2462244c8ad091130060b98bfbad7e15123c5c78b27752fbe382865d3295122650a84891942298c5a9c93f0076004c0088a3d82e205f481448838e22537a3d8c67904d912263e988ad142a220c1a587b1294e2af4a9f88c1266612245314a2f82ea4f3a3d8c06900ce22b455c87b1142925b619e83271113019c01d803f00d6416c8df91c909b2471c8e2857b0a81220e45685fd132a0d3450a803b1942419a435cf1d205e060c80d4851837643da40cd5fb1401205e191832712ea1f2e16280fc89af22c426b886a8f8b2ae450a806700d21ec64ca833d19420c9c49f806700ca00ec0e3914a8bdf1c242f74509878a14223d5c48524011d1e38a99ec8d570afc1aa999e8bfb02941628c008bb3091c33b93bc892b013402586f50641119ebd484511d81111e11883e90bb2187220bc0e707ca119cb9f83c4876f59243d59750873f4c74a5c83c8849b56440529764842b1d2c1b1409f974a2c82029c1c70b2d01468ff845123f1000e0288003082e072c028400380a2000c04f805301964ac204fc001071e193431e843f2ee63b9c0698dd080ab1fac1bf8bf117de2fe45a98bfa80a7308c02880030072032c0298087001a576406085530c8a193431e85a30b4a16242bf824d08ea615c1e34053ae1a37240698e9280a302c4065805100a6392406980df1b8a38f472d8c9a80a7000c02880b12fba3932028c0030162384c02880091b1d014602880b100060084b7d8e4c80a302c400186f10de6392406980df1b8a38f4043800904b6045402880b11c720a2471d81d500a6032c16782152b310146b7a8c22801300e42d385a51d19000e6dd80d7073e) (q (ReplayFast.packedGroup 6 0x27c41cd863933ba25f429e8a1b023e143c838463983e2265465099448b8f09040f898c70c722854347868913965a2c50044898dfa167401c803d09120a942e387f70cd20c64cd987670696230c48189a1139609b4331868f13e208fc31c48c38dfa122415287f70cd2171c3b080a5063207c44618ca105ea2614b358910930b00ec01c8013002200fc51782f4918700ec84547f7925a175c4c38a070f2b0c9ccfe45c78a9a1fdc00085c7140e26f452798c91259171e2a6859d0e8e1d2c0f88011002e01a403586693366104c82085e30c3e171c34889c7142a279432b866326f21a3c1fd823f0f291fde2a6874700d201ac44185c70c3e1fdc400c6690d261b0a2e3c747002e01acb4586992972156c2be83c3291a19a436344898e8e01a403584890a9a171c400866911061a4c36186c733e2187a441c1f1138e0e6c50a480180d201ac31184010fef281c1cd89bc8b8f00fc8d244898e8e019c01f8069091219a418c8761014a0cf48d19197064e25bc1cd8974891307c400b806900d6188c2008ab32362179c54f993b2d1652e42ad83c2880317d48db43fd8b3a167c549894915450c662a68ee285eb12244d041f185a601940348319057607c43a382f50d1a100415282410bae62341a595d706ee0dcc2e383fd1305171e17a8401054a0b4c032806906320aec01e803f04821a34c46834b26d2225432d85c688030c6417a868d08021fdc4c344018fa607c418c88011106175c200488385ea2004c1981f10e8e0c64c9b85d71305200618c881534720c6440a82f5054a07c43a38a8f05a6019403482bb007a00fc32d88d7110a171ea59985c88031c6c18c82f5130e18cc1a9892c83e3100418c82d300ca00f403481f1057645f20f8c1f106322ac415282f4880307c418c8ab105ea0a940f8831915620b4c032803b007a00fc0348401057641543e9898f05b60b641b9888310022a4c442865b29661ac2200c5c703e22adc200988c8b8f0c64169806500d20aea16bc03d007e61fc2e3865930690b5601d803d05aa0b5c8254717807600f48bf82db20b518ce15f95ce87fb18cc48f431987fa623415082f50d1a07c438b83190bfa230c4c5871b0ee2235c3ec92e303f6019c9a586690ed60b4c3b186e91d69230e17a88178d1a1fdebab87b1a6de5ef218ccab7311a0a842fe8319131d1c5e1fe88190d5719a420cc70f0ec50ff60f883fd0cda10042d88ab688031c6c1a582f503e20904ac288d324be0d140b6893687fb0d841fe834b08020a8417a868d0482575c20c82bf2b9e1c6c5bc441985ea09043468418880301a4033833d0cd21d1c17a868d007200f4136823f0c96100420cc8f113161c6c3fb897c88030bd434695d7007600e401e803f057e573c366871b12622a3c20086330d56412c7969077207e16bcb7e95d333f210644e046ab823e282a319c03b03620dbc5ca82d920a91006b728f63031a0dd21fec06b0e9619a43879a1d08be0d843a3834b007200f401f87b104da2f142f183fd317e1aaa1fec2f50d1a09049b4886d002a01a416982130e2e0ff43908633136e4de450043fd85ea1a3412095d326d221b401795852b9e235c36982bf10fa25bc46f8983130a10041fe85b50ba607f40f247b185ea0904035874b0cd21c3cd0e845f001a1d1c1a5868d007200fc12886ab0d2a62fc32b871707f2574a38bc01500d20b4c10982f50e2e0afcae787210c66198c4db471792de198c4c146ab85ea1a343b988d32616497c92b8d6712e91846639861088bf1a443028fd11f66230ca8682510e82176c2c3845f084a184217ac1f105a6259c6c682f48baf0b4c032806906c20aecc4642f585a6253c169806500d601a40338083128a00ec0098011023e28f44ac41f185ea1ec432e86ab05ea07c4033806500d201ac4ba85d703891aae1aa871685eb0bd440b87b10cfe0b4c01f8a2b12ba220ca708963128a1c6c3554a2b85a61ec451589450fa646844b14a2b85a61ec4aff88c125020afc1aa82f50cf21a9c0328039007a01a41a0823f0d95205e37c87050e0617644fd46cb857609b217ac7b105ea346c365951d14151b2e69782f51a361ec432e867f13821c6cb5a86cb11a60d2c51588169a5f289c3d84d1b8df61c1450542f58f621f4c17a896f1a3628aeb4987b085eb1f4c51588d30f0a68244ba82f5120528aed1c87b0944f25b4d0448f786a21c5a401c11f312107c63d8865d0bfa0d2c38b405b80b6004c008801703e11ec651587b10cca200c47b8a2722912de6c3b8930944f1c1c4ba48f790060b4c4a747b1900628ac513866d007a00fc47b866112ea1c1c4fd88690b8a1ec450585e314021c6ca8048f792ea1c1c5bc94c711ed2de63a7871b16f12e3e34888c296f319b42d88a0a9457200c513803d007e19b4b1385fd069628ac33089fa94570b4c4a7935713f51c5e1208716944f200c50349db8e0a35724a4c6670f6123de1698039007e56143b789470d1662fc4a44803900623dc16989db12c6175c49849db93b6289c2fe49db9456276c1ad8eee94570b4c26a8944944f1c6c1698705069649244ed84d5037a18b44a282bd01fa0c8c507d8eb11d5276e38d9a472b0923de3a788198cda16c2401c2d312c21a349bf870516f224b23d8c03d007e67aa319c03f10d23ecc540448991ee047c4b742d385a61f4c24445d9807a) (ReplayFast.packedGroup 6 0x252429e83c7238a136409e94a513d9073e10b832700ce01940e78cba858306b40418ab7064e0b4c4b3866d0582410415093c4858306b40418ab700d2019c19e82d312ce0d34bab87f10bc60b541608a3685ab21c4380832731710b0604182d312ce019c03299dd2d2a29dc0e7845e835b020c40c417f9f661814b7190488107020c034817f05a6019416082bb0bfa019c355833d007600f47c682d50e2d020e3a582d300ca01a416082bb0cd205fc0d6800d0d26024c04186ab042e019c03585410bfa0cf43a3803b007200bc01f89831316237c4ba85131112476c90390851ef6400c194832b03260e6406695b2858305fcc46421793ea29d20bfc36102fd07169bd989306161f2a0bfc2c10eba1d7c03581c50e8e01a42e3861f002a0b4c10981ad0696020c3a580390026004401f817f05ea0034178877b042e62fc36086c30c220944b50421780ce019404181cf0e8e085c4c589811b0a06ec8bd42f58582020c2a842f185a6019401c803d00d2192c34986ca8583005403482d30b8e084c0e2834b058206b4b4a806905a6019c19e8013002205fc17a8517128a0c9c17842c180d2019c19e801305821d84374813d06390b0600980110cea0b040bf84128b8f06b431c96950b8d18e60e2834b010606b4a5c8013002205fc2b1863908260b0231cc1ad0e8e00e401f806b0cea62fc204948f08ca110a209c067010601ac29f8065039e1d1c2098a7514d6260451f8a1d0dfa0afc38f8718882701a4033833d0826262c5188a55057e175e0b984c917f5104e20985d7134e05cc288912c8baf09041ff85d70dbe61922ebd9db26fa4db2160c74705a625744b1894512a625644a3859d0dfa0afc16045c780d2019c0e2833d06960b4c009801102fe0bd42e3894512b20c9c0b9910c8b8f004c008817f0a2f019c0328083039e004416980c108be260451f89d1064e05cc05b8faa88bf104caab8517250225c43fd925a882725f41938cba85eb020c169896303ae277428b8a5485e301ac3a380690c3e0b4c4ae896312be179c8e541c5838a019c0328083039e0044169870f06961d2c01c8013007a01a403581750cee1d8422f82bb04da08fc178891932990bc60d686990e8e0b4c475891f11e224b415f83410cb60a943419898838b0d2c17a800d0022004c0ba801500d20b4c109870f038a085e03380650106073c00882d301821d2c01d8039007a246410b891112b25aec0b690a92502437486f90170ff609ec4aa4217857e00ec01e817321ba0d0c80b82d90fea438c42d976f098615120e2c011002605d400a806905a6084c03380650106073c06081ad002e00f40358945130225f40e281b9326205c42038f4b0fea437486f897110b6085cb4a952b30260f1c09e82f085eb01a41698065035a00e401e90490ef60aec31d8fe885831c7ca3b41ad83e2020c53d806700ca01a40d68ab9294e265419e8327127e07440e0914e835b07c450a81f114c61f4c0f8863881071d2c0f882d30022005c041870f2f9206b42ce82f50cd268742e385d705de25ac4e3888314c6198c3d5918313ca104c34782c109024a1411f96a120810b06a8682c08f5706b404197c903e2175c4e38a630b8e1c242f1937910ea20f4a538ca1190d0b060f882d300ca004400b803f00d603144f283c5058201460288ff4858315ec932874110b2178c16045d781060bd43349a1d0d565f243a58011002e4cf434994190afa104c363800d2539171e04182f50cd2687438781f105a6253c50a89f1267a1a4ccee94190b8e15f436089ed139628042f187250d1e211a17ac1ad01065f24387874703e2019400b806900d60bd450a89a1140e50642e389cb097628041e2861d090a17945e49215076a27b217ac1f105ea298c2eb863999422d4a17ac1ad01065f24387874705a601a403594190b8e18743a0850b0c720bd44a3947512b118e64cd9475139d0bd6034874700d6020c38785c70c3a0194be49419097606b401f868f05ea26ac5278a4b07361eaa2e3d4190026005c035869929724dec2ad84d10786122695583110bc10bd62638083035a5f24387874700d201ac30e87411792142ca3a89bd134e5ec44db41ad81065f243a381f105a6019c032806900d64e4c4ae89fb136a2914a0c89d7035a2a1c2428d00835b1d1c0f8806900ce01940359393010650644eb89fb148a0b4c4ae870f267a19a4cee93070afa288ca8681ad076a2a02041c74703e2019c032803b00d201ac0419393151e247c17a99dd13f6288c29e850f294e260c19e811f064e416218cc0a52cdd0bd63a3808313f61d1c0418a45123e12244da874705a663244ae40838e8e0b4c033806500d201ac17a896301060c6431185c70912251a2e3c2d3063225844ac894f0bea196c01d803f30be68541cd818720e90c6616981f112d6256437e8319128e59ac4a742f583e20bd455c8a550b8e0c644e08a0b0e1259aa2e3c2f5126200ec01f8a0b0bae262c08f848934462702244c67705a6019401c803d00d2153441b86ca85eb07c4169806700ca00ec034806b09120aec18c94a7067a171c4e389a112de0bd4cee83270a7a304c4d345c780d2019c1698489294e0cf403282bb03e200fc03585c7127e240c47899dd07360c9c29e91bd1215171e33182d30912529c032806905761bf42ce8067007600fc035834f0b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27f2498c011275524b60089388923f004494749198022568a488c0112801242e00889d892070044a0148f180224c0a475c01127b923a6008907e91cb004454a48df80224eca468c0111cf1228e00888a29187004446848b980224ca2454c0112611224600892fa805b00440164079802201e21afc35f25fe504a444c52b0b1d220e3508699042521ee0b88b90908f1994a5148378e0a50a20f2c03503c91c5e052871680f7011c03d40a381aa028a269c03509a5206633199148367196c0d947ff8e12332a3fbc6ed01f9139e32484e68fa7169c45c47cb8dfe543a3e2c709190d1eae34394f28503198c14045e18e1a17822d7c6fd0b5d0e6607d839881ff0f3c07f4065882201923a3c0e52b511c66266998e8dc70b34c9642fb814a0bea180c0a506010bf605282fc825b1b8c37286e70259079615f81e48e2f0b14b0146d58e3a36f2365c66b33f5199e38288908c7302949db4611857e67322fec3b3339d178615f99948bb3199c36a45c7869e649a2dec6fd304116c638d95c48b5f1c6cc0f452780220fd411d8e788a3702942de407b81ba01ea28bc78524be0afc93495fc89af1c8c0d344b9a1ae0694802445f83423e82229c19f21ad1086867845121a1104e0dd92de88034994b41937887fb68449e5849f0cd6102434a85a50b460004bc6838f08f262fcb518eb8876f0044d0893cb0476127c34a840923d611d468c80e507d24abc37286f10ea214c49ea850283ab07541db43a188e611bc32b439983125c7a17fc0a505fd0cf60ac97432bc90c2e98a84732f9d0bd600892c3266d0bc69fd80c7018612fc25c80910d2e5f5a16fc0112ef90b5e5af8b7516da60cc56c42d586f60f3c1d042d387ae00dc06e814f0f190b26057826101150b06038806f0c41093e2e8887b08a90936008874127c208f4a5f41fd863e54dc18d41f183765654d1c41c58df61c1467441ad87ae0f7c8fd4175806600c478c40fd82c2093205fc71f0a2251ea05ac681110a20a424294a881570d9428d40a782a6037c3c94083a0ce06347b5406ba2ca0dbc8dd40698cf2092c055826c80cf0294164830080cb093c05f809880b7004403c938904761d0a01fc01101e64a3c9c48742807b199c30697ea80770c6c454831c8073061cba8402f8e0a5154c224017a9fa5094a9440158aba0f0a008c01105a600541a88067058a03f4191801712ba4c944669271141d005e033803f29c10056008801700ce005401f94e106a2090416280fd064600bc48f98eb139a64c2017c067058a03f419180110df619b41a893251a76231c46082a110e24a041a086d90e62178c820401780ce00543368175007e53841208a8f126200441a8932511824a041a2816f14a900560088067014a349c3e98015102a2e6c0b6892c802b0a9400883510482019c0528d27002a4c943a986d30e0a676c3f98885140e27ec34182d6802b019c46088cd250249c41a08373057a0c8c07e401391921d5a008c08300ce0b142fe80fd06960c8c00a8a770022149c1ba40118106019c3e98ab700220b4c4b380150026016c54986fd138a198c1fe8a77058a03f419185fd069609043ff87fd0ff621c492f997d26ca0d044f08aa30db21cc439985e30a22553451b4013810629dc0098011138a0b4c4b3806500d62ac4260849105a9005603382c501fa020c0f88abd0fa6004c00b803f00d201aca7082c115621a4c33699dd2092410487c830b0c3e0f0c2f040138542020c169896700ce17f41a59885126d00460418067014a17641608ab1002600e401f98bf13c2004403282d3018a259c0d6808300ce02942ec82c1156219ac0ba80150bfa0d2c1698967007200fcb56844307f224dc52d82412ff900560418067014a176454981f1157a0b04558866b02ea2adc0e28aa30bce00e401f98bf00d6005c1e2801500d20b4c10989e100220194062859d082a23a44b382cf007600bc01e85fd24224614805921f1f06423c8ca834b0b5e02d41bd845303fa029c0f28187084105d604185b0802700e401f808300ce02942ec82c1156262fc01e82a10cd609b432a8443095a5bf449b8a770382020c49b89e10022019416980c512ce00ec01c801302ea64ba160c08305a6259c152808315260b4c353806500d201ac1608ab70c460aec20042c18fa6019e169806500d2019c15d808305810b5615291ac839f195422141ad816e3f7a033c08300ce073c0338083131e1bec1a889750eaa020c033898f0df606b4463887105a625141a888c12502676c36c872f03e2265494b83b333ba25e2160c3633119073e40c898a835b020c033898f0bc6073c4c182d3128a06b499288c12502555c4be41ad80ce020c777898e80cf07c40d680670f89073e01e803f09ad019e0d6806900ce0cf416081cf05a6258c10bc7073011073e1ad870700d201ac19381cf0b52198499288c9118e21cc3f18871042e178c30f8731304a16cc39b86d90e3e078c1ec82df09b24c944669271007200bc7b194b906ea0634ae88d132182011c47284ff2381085e0e78327007a00fc6ec41cf807a00fc0e784d7039e0c9c1ad821714d60b4c4ae81bb31b1085e1938693007200fcb4b91bf1ec626d420d91c3238e161c2be9456839f0c9c1698065002201a403581cf33ba085c4ae861f2d160314a3489d6842f00ec82d803f237e019c009801700d6) (ReplayFast.packedGroup 6 0x59723e4c70d057e1f22471c07529cd2386869841b1e612376796841b2105227e11b823d05fd21e605e82af335d21d615f8d4090831dbc9309574907f570c60d870d19fd20f633486930d8120ee04597a49043038cb9c481d81b25e4228bc3550a2d1e86bc2841b0f4120362d087110ded1fbe33997ea8fcf1c443a1463182e218c236cc70f0c0a3f44a8698f7282e1d041f88167007d18c646c87f506861b7c5fd83450db218c22f0c8350fbe1c3408f85e12ce61372171c35105c51f9612083510d060a9432e95090fe62324ced86d30e251ebe1a887ae8fbb08acc7847bf86a260023dcc7ef06ed10461f984c0841f1a6cc7b93210782553410782310f6a1bb44888411297a11fc1f980e7012201e4049963123ce19c4bcb47b5aa9a4c84118820f07821a6cc7b87bf0a0266c409d815b1172253c23f42e38cba1d5c140c8c9118223343ec92812f9506760188035006e00cc8238f1b0876410a0cdc3ff2619004e0cd828100260672117c52b27e5004e49287b505c6004c542892b045e0d743f2401385c61f7434387b90bc6004cb4b86930fce1c84cb288d710e608bc406891c845f00d401b8661045d1f7601a80370fba1f9c3908685101a305448e480d86ba4d0a3f3c035006e24f454b835d0cc21c0c2dc87e59df24c923eec035006e00cca0c88fd13aa0d7433087030b72065c3db88748f73112c01a80370f721f7433087030b722564436835d108224f445b99dd12111f764bc8a968f7300d4390996511ae21ccc12891d06ba4b6a009c01313661984381895310ea20f44af899e85c70b8c1ae87dc85c71f7400987b90fce18343f282e311c51f9e1718a048fcb1c444a29697119e19ec17189eb14261c949a147dd8e2224ac46e860d128a233c49e89012a4624223dcc9bb11c200f430693f30b7e07d447247b58f6a240432e803100660d743ab88cb0f6e65ea3dac70512be527ccc840138cca0ffc41d8971103a206c40f88211022232444f8953002619f4bdf95ff0eae08fc1a589f92cca25ca009c66512e2207440889531076004c1ad835d125627e44b9861b8c1a542a2f2c0ed097516de1f584ba86bf0d44935876e833b066c0ce835d121d0676487819b13de00c4019835f036e06721afc7b9119a558a140c19b050224ba171c70512be20e4463956285030d740198a53032e1ed441c8a090e0a257a009c665002625c20cdc2e306be2824171835f14a600c401a85b7137e0a04546819b252116de97a819b8696066c497435f86be19dc3878763069600d401994a70b6e25ec487870d057e1f722dbc34b006a00cc2db87e711dd16de1a5819b806200cc0b8896312ce066a1afc70f006200d40198677294e1d8c4b9834b057e24044f7817112c6638219ac7e510350b8e55a82e3066a2abc492852b146a1c94299853511ce19b426f89df07920ed42db8ed712ca16fc47282b70d861b24cd38693090216044e18abb07f6186c8d3827b06bd16fe25a82b90d9116de473853509be277c506852b146a131428585e30c2e252442288c3001e1a4c55d44df8cda4fac4a49182866b28342958a35098a142c4928037000200d4019833511ae235443988390bca137c548870d131a07dc8258e7301f90cd649285b7066a277a2dbc9250a5628d43928a0d0a6614d4285844b076a0f242db896f106a203496c45b7941a00dc00080350df21c243868a91131a542c0fb85bf1cce5d92171cab5124a0b8c2db8a0c8eeb5cbc3c845b7956a506455d877515221c2441f8aaf0b6e21d441e895f14b120fe01b85e510da48e49914775a8322aec41f991b06660b1452c85e3098e1e7ca2e81fb069624d43ba887902e2631241fc98d0e1a00cc49a835914b2257ca1e883e8f3f0ccc16281f7063a398417f45e58e1259722dbc035006e1e7c34a8a910e12549c2db89c30bc65a5a19ad41926462aea171c92512fa261451a898305c61c443a042e3b236263439288e7006200d454885e5155e1d245068323066e0cd449b82e3130e270c1408a58930f113c3b88aba85c72a44385803500660b8a4c2c983124a277c34380350066261455799dd0e92233c55d83230df20294390898d0ede0b8e46a87e305c60d6449a4985930624942f28a910e22233a4bec92513be26144be93f31521260e49289df0bc6261c548897d92fa1a1c01b803513062aec390876f11ae21cc4c5498393066774557498b8b6e1c24506498793be24943068985955e260c55d87210d0e2964506876d1269260e34388ad2a6625944c682a5016e5d5c4c0c7f30fb24f0a4beca350f562962422c685076a21122dfc035006e00cc82285bf20dd25e64ea8a8533ba28843d58a4292eb16fc89d479f8c1a1e7a4b8c031006e108a4b7c0370066142c29584df098a28d24b0c35732611f9e15f87e6924b29244b089248fcf131c38698e90fce0b824b5c035006e1c2c2dc4961869e25821a3c6df068d259e3da84c7107263a24b0c96112c71b4c3688031006605c40cd93a50f652586018803302de066c3da883913fe257e26398e892bb1c8ccb949598cc24c9477c895292ab5b6c11d88de8027207c009483b8e0a131cc74883b103e00c401b86650845254e01a8037045f1c0c2dc4011802208ba4a7c011175125260088abe911f0044447494780222daa3dfc0110f7d25160089370927f0044abf49378022)) (q (ReplayFast.packedGroup 6 0x321c515420586de0812650c045150e3d7c8d2919920aa441c10d8a08990f06840cf8fa4938f271c64381a1033e3e5a643cfbf034a428a63bc0e500b5114e2299176957f42ac7e481a521d9296682a86ad211d26fe52c910688a7114c898445f957e26fc22f90ae9397272c8bb4c7392de305c0c0908298e3182c03c4c3da0aa06048834c19a0fa3de40c39126982f4ab48a24c1583ee2422609d12f033e43520e7c643039d3036b75950697ff5bac5ca4bc58892009420694dc956b2ad47b3818322212ea64d0829301e92ad60c28ab495732ae4813818d1e852e6e0c0818d1e752e5631e864d087d2e4616282fc91231bcc3788890971306248784b79831a203a511c04314452bf6a2096dc80ef01dc57e4b6b80e201b429e4b5387ea188457ec0730a792afe4df909c91075fb4ab9853c83b307644414abda176067c8814abb995e110a54fc25f2539272e9eb902303063c9a455c18703a921ae0ad8a9e8fc322ac43589cb0fc2405a55cc18103063caa55bc2d900f92ad60c88f3e95673d440c590f09563368472649d583ce2752557c25304c2195a551cc39196a30e42428c70953f1d34bbc4a9baf7602ba54bd05f0302443a54ac3192d81291654a8a4520712a56c3a8191031e3c9a522d0c31ea1260e2fa85ed18ed0f2635383c8829729140a5480f8d4e260c241848b15e91cde81e8f55030e43d21e4c80f2df109961f383c884ab095413245db830e3d321c3c74d312664ec1c385da8e6b19e422246cd8e6a1b3439b4a93858a0bfa548c31906c52a3e3538c190bea305a3dcc2a50f712a36023804500823f4a53dd44b07ea29ea543c033006e00c479043c3ad62076c1e14a23808e288a0a5c14b201e05148164475917211d253bc47707ce29da0d6c3d103592a1611282192279224608a889095033ec40d1909894f7188430c823717fd29de34f847b078f11dc20783c694d7010c5354a75833e4472522c14914890f0e2d386f6870f0e1c1e14a6b808e011485a422d809a08b403c4a639fca3f8252dd1451fbe068c85e4a59a28a067c85e4a2f9fe245940d190ca91c323845174a439486075a52ac6450ef5052e0a5814902824292529ce9f1d3a1bda3cec7a90f3a5e424dbc049136d238647081a1033e3e12470d00f034a3e2246ec8dd11c1293e5278a5301b2034c7874a539e9a03347e44a4f81aa03740678f129497068c7ee4a499ffa068c8694a45829e050c8084a438bda358a51fc65d0df636aa51ecfdf228a06848834a37a64a1c0cadc4a31854228c44154a35a25245c40cf90d294630db4ac74a1d82922872517cf87202e068c80649e78c42279c03c41d383a60802515cfb50346426a511c0411f3d04d607c81349443436c0d1900a943b05340a090ac9437050c0a89012942b45ec1b691e08f4b03b426042d38f4a0b4a507c6730e2249da506c4e51451282e0b2978694130f5c9cd4a078e9a15924ffc63d0c9a110a4fed189043246624fdc229322d22ae43581911155272e0c4818b1e3121ae7a3886a91c3425c87381a31f5d237660681a1033e3e6a3d0c4f12eed01fe03f89cb033e3e8a3acc291298101fe87989cb1f9901f60dd81b715cd002e03f807d1f4d00163ac84d9000a002c3d0480baaee0282182c1cb2f925064387874b140a15fc2c58589267a51043bc877d29721d143a0863b0c8a0c8c95885210ec601c407480e3060a3604186817927be1bdca0285a9297617241758a9b13fe281c4fd89fd11c2237420d880b1eed281e90192252106434c4059216940b1c3cb7f4a01a4523dfc20d920c93ff2f4c5bf980d187927f67fb9123034a43324fdcf7b0836481a4fcc221044a45f24facf952052069480a49f187d613024f7c4c928ce44da395c1730e5527b629593be93d7197c442881f083e678435749e58e1a55c24f0c0a50b4657b24efc5930b1e27760b180f105bd276612385a10ce6195a174c0a505d1275e34e952e820b041443b494f8092253a4eac64d0c8a11e24e8c4e501f24eba4e7c1650a7127369ad817331ad135e15f834d0e0e135a3dcc34d0f71272e0d08d0c938f3ea487081a321252716b5d926125f1270e384870d15d127068b090690302446a4dfc133215e067c0d18fb68c630ffc31849bd8ade44a24ddd1172232106c79c49b781ca01e24dac16d02e62cfa4d9c72128c50c7e025804d063d26ae4308572934f4984d1c49a1809a08c403c499ba11a06048bc4995837254ac0b798ab10b9263e278831c8bc30afc2638171274a17824c6d5912cf518c60b883532ff618c24c5c70f0eca261ea118550894b064c0c8903a89431294250807891df1c243868c1e905b20b47a49151032640c2416c82d031e23ba4c2d6252455120e24884831629260e5a88afd090a2c3a4bec7090b6925e67b49063031a455a4b8c39b10b2215c40f88390846064c3e2496fa20e44a4356913492cf5d9cbb4817c92cb0a449fd8656868f497c98581713006151431b8346876f0edc1fe999292c7178cc8c482d905a41724afc6fb2d2125660e590e692a75834aba493d9aee2e22497c4c90ba924ae05283330e850d0615f834d068124963879422923b52d4ab1490f8056009c26843798fda05bc1bc87b292130b1419982fe90231bf440888710b6a1cc40ef832305f523f60b781b924fa151a477d03103223c7a473cdc12cc6) (q (ReplayFast.packedGroup 6 0x1d3435381f316f20ccc48482e9070a1f9a220c4c717f507ce11981f304b224220f9c42d0ef208cc22086a7297218ec3258533014a09b417581f303ee18743a144418aa21102119cd67085a1a9c98e877911022de455d83ed1416192ca20957319ea5a9411989b71b0b05e403f47e7add2578c3f34d67885a1de4325863b04de33d6353842d263a1de44408b7919ea359c94397c906c5359e98e9441018d2de6324863b1aee110c2c38b789497292c8a14cf5885a2aec353931d0ef222045058ca182f2321a5bcd287195d2aee3a6815b027a00a4087810d16f1282e324863b19424a1c5058aba994316242c69612910305e44404ab58322063c7964a858b0e12da525ca4b217522961ed83d523f92206216931d0d4e22943878a8511022ad429992f72d3530560d09006957b05240a7905a956b220421694410d4e586c94382ba910310b498e88a50e1e1ce43bc854f0a6a14cc54287110c9618eca2086a70aaa165425d942708be01bc09e80271101153e35384b70a9d2a16452873902ca6134216931d2906359c2c48d1293eb32841b782a71ec6363c82d48a5885a1de431d8cf5114a1d8c2aa48a5982a33d42c4842d0ef21914a2086a7114a2ad4072886b00ff01fc89948a586c610b4a208c15114a1d6c67a85890ef2191443582a51579229660a8cf50b1210b43bc864528821a9c5428ab501ca21ac4fa8d8511492a1660a8cf50b0e16242ed842d29721c9c00987790c8a192c31d931d04ca296439f826d2b8e08dc0ec886b14d6052c9f28a85207d33d660a8533085a1de4325863b263a1a9c67a8d8d0b2a12ec079826e9b1b10b498e94412b161de4322886b09712ad629a8533156933d621687790c7668741b14cc1a262422c0c38f7e982b10b498e92870ef21914a2084410aae0c144358b9b818e321a2edc5db203e2e6c87645db8bb62e6c0c18f228bb7176c81a4441a50e10b498e93db08812af655e914288831a9c25b8440978b1d343bb809487730ee48ad4213915a084a216c1790859288640791e89117305c5108a5b0d5a222a5bcc80d2dd129260b38538947b06347af488b949245c2220d1771efe48a45bc908a885b222c21685810af611043a68bff01f9271e1c284d08883271c5b58077085a157422095d90b02160c3538c872e9a056cbb488ad07ea5fb44ab8d0d0d5a28f255fc6ad2405271e21685350a66222cbe4855d088257642bd85810b061d344e3974d2e8600a4086880d07522e5418c8a5586c6326cc1849c7885a160c220855d2bb2321a249cd8d21151106445842d0b0215ec22483ed0aba11045e28b6b0186124a39ac4490cea51fc222840b0751124e29e815b0e691106445842d0b0215ec224838f00020fb4220974d10d600a438883a8888310b444585810af6584c3bd97c908920fb42ae8583178a526cb1986a708821cd441580c9018634ec149806f092619c41374735885a160c2bd845e888311241f6873508160ea460a8362885b10b41f8853902ce14dc353888b138e1104ab949c7885a1a9c9438caf08d65abc1f8853902ce273c492c9c7040b081466748a59e5e330485444538cf22292216c8ad085911063a68cf52c86158a216d28727b614dcb0d86a7057610b4bc4873d14aa34ea216d61b0d4e4a1c15d8abf0a6e222c3a6844108a6249438786750ec2158c216869f114b095c32b44538d4e4a1cb0d82bb27b614dc945855308a51106b0d86a7250e0aec55f853711161d342208675282e158c34f84090126110caee84788883586c35392870576222c943856318e6154c34f840907ea11045e288a49b0336048db4c738aa6344a52ccc1712de31cc0c08a589b1f46fc504910c994332848c34a85a2d23d5c8a290f7150a2822481c6e50de61bc44814cd79b1e335a6c6d177030244c2448c0492c8a021c4484d85830206347a24d81a30e173c8d44d778c76670a6b3c9cf060a0fd42a7c54f1a25358ebb78742956b016c03082ba9117358c2bd855d156a222c8bb91dd22620db40d091b323e220ac8024d638aa214dc353928719fe586c55a928b2c46114e3a68d13157e594c2294d5d8e1e1d9255ac58329d928c67ed90b9034a440225cc4b9226120ae145931486d728c4415914506d64662559cab51566455252ac86b061a29526a8c0eb00b534ee60b896f033e28d44df86ad21b534be0c2818120c9349e8b28d1ba916447a4f3c8ad018d14fe031805f0a7d222e4f3888b0af614da244c48926f5332e665905493cf222c4f386a70bef2dac03b85f693cf1a9c4458d1b0a6e160c5b580770d4e344c1fa89e702b6114a68dc3f10b02238e471853e9997423c35690829117222c66581610af62aa429c94710aad332e445874d1995346605282ed0e85344e91491b30d5a48d2665cefd01f9222e66585830af6222c3879a1d0c7a21ac2294a819f8e2a040d0819f1f39343660b896f03423ff2680c96f03423f7a643cccf1523321c7dd81a32141222e665857b0b0615745488453115a222a548cccb0a6a15ec2c1855d0e9a1a9c548877708be5d3418b974300520434bba880d06c624ac44f84929523332c29a85830ef6191446e97431521332e353961b250e17dc2a88a0529da1a9c9438cff2c36332a67fc3f10981332e55f84532e9a043c5484cbb8d4254ba65ac2a52f812afe35385a30b42331469a4a2b957e) (ReplayFast.packedGroup 6 0x3d42a9874b171202ec05c40658152184c29886a700ca253c0bc8a9114a9019605483f50c06019410284150e7e05e401c89bf03760dbc4da910c840b1e94b9e87f70e9a00a428440658152184c39f853100ca253c52d81790409019620480a92d2a19c420a87390e7e0b9422183a302f2154c3a580fd0072321c68d83850092019205cc4f10f422e243e980b901221a9417a417589ea08e201cc14b02ea45c48a2903f229e3d5c87b90b3103a0894021879b14121e9c8b4803912e90c7e71b819f1c2108e650d877c815305e4353823907e20b94b0f80a92f2a5d8c661854100be056c4ad84c1085e0c7cb4a85530e961d7403f88dd00cb13b4032495b87e21304452c46d0866154c3a59643012511fe2a882e4847302a4bb193db02f22de2054c1cb047213d48bc86a705ca28dc11c84f709ea02a467f84b701ce11fc4ad94170aad02a6353852f05ca28dcb0f823909ee13d460984e3082a10bc90e8abd246e46d4452822701b6011c54396010f061e343cd8813101230547b980a920ed30561bd960907752af62788149157a37dc39e95e4946f28dc11cc1790d4e08e460b8a55870a1eb4667423985ca14bc3538b790472067c0d18fbb14aa039c3d6846d098229d4718843314ed08e635390a1034208e43d68fa498273464ac84baf89e213dc1c68b8891c7510c6c247ad88d629523d1c10b10ed11264718448826b1e8c3d6813485cb0b940e58c13182a31cc5d797a6982b1a9ca3f98a71a25304e17283f1039615045d7c16732ad2de669d8a3789ea1f1a50dc74d0f41119e1e8846693ab198451b46d98cd21b62051c18d01451c664ea8a4a826b050409a440f8292286a115c40b32cd07d630981f483b308ac0ec431f881e1c6217ac31f05e900fe1f8803e928f08f45d747a582c24af2127c687049d119e06c846689df40148bb81a122610b964a3873f09de0b9463944ef9dfe3bf4353852f09de58743d29233084e11a422944ef9dfa1a9c2779695096e251c3a6873d0e7e14bc8f88d6309da13343bc8d770a3a0bac11944ef9dfe13bc919495b8612686a277c9470a625084cae873d067a11ac55542e5928e2de44a3873d12b66874320863b2e021d2c29786a709de1bdc172823289df13b4277964e977b4fa48da45098ace1422515c80f1455251e8e381cb177a46ca032c36700ca251a5dec36f22ed2ade7548e4d1bde2adc7364b89809613c44a349a789e22ef21a1c9a706852de639f8d1296a71d2c07e447f8c8e194423f4abf898e17ba55dd079224a061c7ba4a8d81e212fa531c06b233929560738cae94971934322847a93cf1d0ca0b80a506c5260e9088abf23491e7606c879c8f8f48ac3e391b491c751fc1f687353269220e9138f7d08364822440d93715b907564c181d490d75764acf97730812666a156c2af055a01e23f7c7ef10d640e40c2902290d71fbc0c78b888fdf41848aa818122211f9e8979087030245d2356cebd030a38b20fac1f50fdd17967c78f15030e3eda2a7cfb904f643fa216cc1322e90e168bc8239a266067c86c41f3a2ee3dfc0c1913083ab5bcc63c4067885a1de403386450e9a03f2033c42d263a22b4353838511061a9c21694b903e6019c11c8a8d070a2d4cbae88ad01c2332c0ea438583e608e42168a8d2eba22b407087790c8a21ac052870f14a9075660b896f1a1a34043568c1480cf10b411c81f30fce1df4bae815b027a153c18b85e5070a0974440825b00ce0c340ea47e78a9e08e40f980eb02b6071a1c2c5e50a9e08e40f9842d0d4e1df498e87792eba097431d86450ece21ac18b80a50e7a096c55d9863070a075664d849303a917960f9854f01d608e40ad8e43027907568c0918b2372419c0ea91148a9f08e40ad85e52fde153c21685e50472056c3bc981130c517962a7823902b607cc216874d0d4e4c743bc813d0c761914014810f021a591cd0e880d0e7a5ba4c3183850bee0daa2a7c1f30d4e153c3f383f111c650642f247e78a9e10b43f3454f8472056c0f9842d0e9a1a9c98e8779027a18ec3229a1d2c9a153c29985e51a250ba60db9178847307cc17486a7085a2a3498e825d2bb2510407582bb0472298c8bc488babb201fa174ca8d03e61a9c44589e705d210b4525931d2bb1279e4f381f3151a576455547e7951a1f9a174c43505d1222e216931d03e657643bc8645151a1d343538b79199630f444580890e72611a665c435150930f6216931d03e657645468c8697f730f48a24b79885a48ca546c49703e5282e374831c91034bd429b45f786c6098c17f438587e21634b0e41f3885a1a9c0f98881070a056c3bc931d0a7a0fb45bc43858d4e07cc2fb83850d4e07cc21694b916a6282c29b8b6b0b0e2a34a0c94431a752a360f985370b0e292e353842d29722d4c4454a0b885a07cc44083851416165424e99ad14965104a134a4b94964f9c85f48818d4e07cc2fb888094ef259404948819102279e216931c91c70fc447148818d4e07cc44083f116d612ea440ca0b283222040f98b6b13cd282e0f9853691030e140f9842d29721a9c53b82651102056cbae98110efa0c345438317151a2d4c60b8ccb029227d46864881885a52e40f986a716a60e1444547e78b2a14da1c2c1f302ca2dac0e340838106456a174c3f10b0e238a119d6ff06c507ce1199451085a1de43228233263a)))) (q (q (ReplayFast.packedGroup 6 0xd2c2a544998a963382220c54b084b33ac205c8af163d0bd61c6823b0a620d2c220866908161094520849905ea329a24cc1790896159c0e589b5167e12260db90f288ff1a144d9440b88160e32220c34b081611046a189b524b911061a58425979e2152205c34b0376142c24389aa871b08ec1a5850b071a33e467683a3084a345a1d1cd890da62f0a1c6c23b0a62102c334838d084a29fc1d144259b3e05e42a893cb0ace10921c6cd9f02f2112c2b384411a8a05cc88e8367071a1542220c44b0ace05e4212c1cb03761036c8f90f288170d2c2058d7532123512205c50b0816142ca66850b0931102ed228d608777070458f40c78cd2031a1d1ccb905eb1a5417a86c2871b19a434b952f05ef109436342f5894e2522172d63d0d8d0aee19c807884a34c3c93a87548477094411d82918e9603f401c94a7069638bc0e5829116a234fc1bc8c0e852305e40dd903f21ee0a2c08f854b18090a2e0b98b4484a308ec01c8d711ab634445b7834b132a529c641423b8072154c0e582f70396658c5a842058072142c6cb82051a2108e66b899391ab508166b8887f1ab503d6c9c8d58818f680436384b1129102a6a4c953e807302a407a8001071e00e412c80c704ba27fa063c5a10b461a9c77680c70472660a063ceed00020e3c2d085a30dca1a9c297853103b6505438c8a99154502a601c80f504b2309409f8001071e16842d18f091532395c0548a430382031a054c13f0b42168c37280a9040a013c0a5caad150503d611d96950476052c3a580f500721a9c285969f04a20a2c17a947f04ba0d84b2199352b222804c718b0715fe116c581428b8072052c387825104be1d82128c23b02961d2c01c86a704a20bd4b21855084a3052c3ae80392d3e14bc29881db05220b9211dc23b05160e3427a814b0e9603d401c86a701fa5a7c15d825d07765d8c17a825f04a21a8432b81792e820e8a1ddc039057609740a5828b2d3e1d2c07e823b09ea03d429785310e1e076c0bc83a3939628aa15dc039029608ec07a825d089108ee0a5874b05160e340bc8039108613d4353823b2ec60bd43508a9f2e82321a11dc03902960a2c1c685510e961d7495c84ed02f2210c27a852f0a62076c11d8d6311b908ee0ed823b115a488c35382bb00ba23741d0c777153e102c49f438d8ace0a2e1459232863f05f403f428b8072052c3ae969f0e9605e414591f286234fd4147428b90560a2a17ad5732fda1502172d1f3007214c4297814b0eba076c3a5969f02f20a2e3d0807e833b067422241db809231da0a5c14b00720a2c5e8847308de154c0ed428b829600e4b4f80f505160a4627a8ca0851711dc2a984f7155508e6521849103a908ae20680c48297154c01c969f01ea2f4427a856704ba08ac3bd9613029508ae2a9882b1555067620598b28297155c3a680fd1eda288207ac0390d4e0fc4b1096b7081203d43a5814b08da2a7a0a5c6a700720fc4b5b9621081203d43a5814b08d22a7a0a5c6a700720fc4b5b9621081203d40ce80f304560fc40a582050a8108ae030804f25060aea0ced99b2ae503d607a86a7033a597c11587ad145d08ae353803907e25adc0ce80f52c421024115846d1e0a2a7a115d65f145d0816298803e833b3094353803907e25adc0ce855302f213ba0edceff153d0676145884d08da097cbe7414b8e1e150207ac03907e2056c02580f3123e24b44f3854081530fc4372853100221d0a01cc2e5007202a469a83f101ea1a9cb0f85a10b4630947848dbb1bea395c0c696e681eb304cb8940c78b42168c35383c9330502a601c86a707ea5b1c6c388ec8073072c01c406ba0da3dbc0c3911e807305e401c40658c7e1944221403981520b9401c80652f4e056c115403981520fd417280652e261a9cbd398a700e6059c0ad862101ea321c0638a35137e00e4248848503ae0a7c648806b054a4c841498b98807300e40dd81d7053e3122063c6a707ea5e9c039862102b6059cc5397632e26105433882050072110c2dd80c71a3503d603286a719860b94bb18cff085e02a4c53867107ea5e9c03986210d3610242a9874b0eba09542e440c788520e1418f92b9033a1d640638297181902ee1bd83cf077501a651e905480cb11fc0bc80650a6201a44a782e5085e1094054873901ea13c427b838d017503d6054873f00ca14c4034894f124901a60bc82e500ca10bc353960b015201bc39c842508660fd4b0f85530e9601a44528c8680d313dc27a8baf00d25f7c04c406988c602445d7406582f2019405486a707ea052c30e87390a620b9411c804b09e213d427b80790aa6545c3a589a70dee076c0e680ad00d2032407a423980ca02a435383f50296187417287390e7e0e144df84ed09e601ac2a9874b257206742b386990911052e0548739029613d417285530e961e848f9414b85ca052c0bc822b990e21ac2a9414b99420b94054822b00ca05e411882370e7e28d41c284f3029640fc8a78f5721ee44fc455913a84572d4c2a9420588124fd20cec3112641052e1c28237033a08c40378d1b029610e4bc780250182030c148831f0741052e535814b13e902e60b9844080cb19c4054873905ca019421d82630b91019633880a90c06184c39c873f0a620fd417286a700ca13c427b8175045602e44a781790177154c3a59223171102e6298804b00f2) (q (ReplayFast.packedGroup 6 0x2f94c648b7c9313216c46c8a1089d31a2c27442338e1e08ca274c171080613a20f7c1ef304d25e6a538bf092eb16749264967b41a1aca4adc7230b85253e8ad8f6b0306445215dc0a50575247e73087e08c1755cc48f438b821e0e2a105c20b0c16177a49fc241196924b637d872e85770aec3a247a78cfe1c8c1af44e9869e13a494a87a68fb70d5c0b8951084a30d7412845d187361a5c33682b11dae1b1c2f184811cf9123e15f870d2b75113650887db2af508063f999da82a7167c32e86fb0bda1c743898a3f1192231c43e888510e263bc2e886af31ce1cbc10c83b1091e11340a9878f11361f4412082430401249ea9980fd28a12496342891c8dbb4a0436e997c91db121432f86b30dba65f444a48e783ee2e2a31ac69b0bbd152631a85488643614c19040b58cbe02d2455c33306c21c5a452c3b5049d08ce1198d5c8c0f1a4430397e107ca5eca43fc5ed147d213614f8cf290871314af84831906206140c4903c9063409c0c790f4904b444c697915887bf0f7c2ff8831093520767158e4c90035b0c72047f78d2e0ac4c1e47d3a0ce456c0c091148f5b008405781f28f4f498c3b942c786c60b1c0f682fe8f4b266c89944a5894a25e2298c53123b912962528f53031e3ca2320c6410c921b020f5c1eb22c51e8699e94412c2d1d6633b95ae8d8b103c50e9036873300cca7183988437086c11291868d7b00041c789fe8a23144435e44bf80ea01b425f46bd988a144c62f46a59fda431c0d2911a8ce326f487b4651930a45e22ddd3fb0d7a1ae4be8447b88f603440668f3488f73ea406b8f0c878f0f1c2dd97e4878f1a5423d97e50c0a0f1a31fcd8b0635187650587448c270fbc4d04603904a44720f5c1eb14ea427a208c0f30d7e10422e4c73b0ded04860a681208a2314442868c5083d7067c86441dd83d607722ddc3e908ed15e63a487450e2259f22a0c02b00750a2e407828a8a6345dc0c7908a8a5f35ec1ab8c308a1330a4576835516d913de07695de89df01c4d0144ed814a57b2260c67d11cd12c638287030e0e2fd2255cd292dc1123637e873089130d64d1a44838cfe661223fc5131ad5104e382871285770cec15d43a392921d021d0c4b1095601e218fc24900590bc624f97d930f6192c129983c81731a5424f80b927950b968468f81031a45e204ac0652c7a025215ac82b284e1b1a159d1331f02061c8464291886e1b1a145c4831601097e12f903b1ea6061c879425f84be40940c18f2884bf06340c08f40840b191431e845d0d81068e38d82bf337e490a0cac0e705e105f6349983c82eb487491b85cf2325042684a8fab0346438a054c3f507e21b1202dc66b05c900e601c805d01524f6c0be4039821202a4b8081090a5e02a449386450c9a18f437285310aa200e402d80c6807314c4054863d0c9a14bc49385511d0200e4a908e56821302a400085a1069605d4084819514f227dc5378661073626c452b89d313b629020cac1951dfa02a20edc1cb156d06562ab80a902ea14bc49385310c9a18f4372819500b75a8c02d41958c8a18f436186c71dba59420bec04b009241cc66b417580720d2c0848cf3032a35ba084c0a90aa6072c0dd8e4c81735f4423c40a982ea13d405c8179015214c4297870f03b65a7c64340b98172042405485310a5e154c11c80190036246c0be825d02565a7c4e540b982ea13b408480a90a6214bc01c834b19e634fc1028d6f0e961c3c37b82bd017108160b98a732536555c1568bba82eb02a4298852f02ea5a7c11c804b0092006400d831e82eb042405480391a7e2d440b8969f02f21222084c20502ea41240548531267a042427a9695105614bc15b82b912ce321a0bac20505161c3c01c80a902ea14c429781db060a05e412f83610ec21544911874d11ba01fc3bb92b9153e0e841fc8989139a2942145c2050e9a02a401c80fd2d3e06ec12e855302f243c44e5828a840b081405485310a5e5a7c15b82b1057208e44db836712ce012c46e423b85660ad403c4239856e0ae403c420581520a8401c834b0476081401c850b052208e2102c0a9054200e41a58205047708ec6884205869600e405482a1040a365c11dc1bb090e4cd2102c205091a54fa054c23b01524cf427a90490d2614c433686c30d8e1ce430b965f178a253c64340a9815208ec01c8cf32d2a32dc69f84c70baa22b45dd4195b21234fa07ac57913b502a611d853101520c1407a8693267a19a440084f502f21b1c30b894f032903d607a823b00725a54649834b19ce06ec0b992a1115a2e7207ac23b01521c3c3a6853101ea1a4c82486691436025440086170d2619a4363894f060a06560dd8cce81eb08ec054874d0e1e5a5401c819525720af41d18cad01ea22b45d840f583760d2c07a43a3869602e20cac3052d2a0d2ca208179082632b45d881bb01eb65445a240a984761d3429880390696142c05480f50d264cf433684f50d861b1c39c86172cbe253c04a8c8681eb343c1d18ce6815308ec3a685310696142c07a8693267a5a54276866d0d8e065424080a8832b5dec36186c70bc6592c15e80b91962297c6a58949032a12c463644418cc2276a07ac34b0a16533401c850b01e90e360dd94ae85eb190432486c6847708ec1a5838d05ea11043348fd10982338423f8cf0898319a47e8850b094e339439094d0894f) (ReplayFast.packedGroup 6 0x98c17f81da83cf079c4268a6f025109c6bb5818a82530a64094892b04e10a667818089109a18f414c80390832154c298429983ce1b940948743011221340bc880104ba0a6438c82fa8533191432786eb2b3e2244187830d05310bee32285692bb2282c3bd41299e0604a4044873f109a00041c7864d0c7a0bec22183fd148200e42ab896f15610ff6044812902c20fd4426853885f702240b083f50e7e213432286f30b4218f42d186e504e21ab429c8d5100721b1c17d82df846e3312138d591011104a609481e782f24ee2094c0890e7e1bcc538808903ce1cfc42686f10c7a04a427a8a4127a609c42a98bfe84e302241fa86450c7a1b9473a97731aa21b1c6c395df015e0084ba68cd682532484044884d00020e3c322864f0b4218f42d1961b198a1b1c0948b95103a12ac13841298c8a04a41fe8562825310ac2ab408994d61b943a2808905be0ccc09442df9822022416f8aa903150b7e04482df1552274e75f8e4c85bf02240af86e50e820b7c00689d285bf10d40768e7505bd274e3728741047a0224735815f0c7a39843568aa9025600844e980eb2ca2335c7688d26811329ac0444a7185fe098c17e4a6b909a072a044c08914d6085440e80ed274e14c437287410e8a08f4006887706c60cecbb4408994d6085440e8001071e02243268a9b0c8a1b943a0800f1b0d29be0068e8894d72134006855294b700041c7864d0c7a110c2aa4a1d9ae6374a426c84d1e05286e72581471bf5282e1868cd6909b1b9477e857b0e8a21344fed5332de9274e322864f0c7a1b1c6c388bc909b05e44268801001a274a400c8012d86384c0c48ddc93a73bf42bd953306c513de32285a10b461b943a085990e8a0fcc09f84f733f251aa0c5cda11416368c0c58e1292df1b94bb5962b0e8921362c193f70dca1d140b185850c8a18f4958984d1099247e0b186450c7a61340e3884d8d8e361a2e6c5cd020a247c3d1884d020a173404580a51cc20cf45c8491f82f2247a426ce591d8a061471b46ad8036017c09545cd82f204142e6874b0aa61ab2338c0eb13a622ca2e6c5cd02f219c2356c6ad1c9d1d4633487628b9b04140bc894e85db075c53785e714e104160e58105001a041417685530b9a09e4730881c8b9b398410a42ed820a0bb423044ab84ba0852030c06300c21d42176c105011612ac2e682ed1cae33546fa45cd820a308c255c1050c8a18f436186c719021734aea447d85ea671a234c46f0d2a11acbe886c683a311ac25b415d87ba286a082c46901160d8423e810501d265d40e8815d058a17da082c47d0956041477f8e610ce3591464341058956041423e44ab82f2124a23ec469039605e40f9446981160d842a9421b843627f2148c6930521042608484691f82069485244698342067c7cc44618b42168c30c8f091cae070423e41939d06368c72081931bb90c86190831a842b36d4726408b82f2072c0458215069e387c72081c113690e4e338912c842b0e4c234846110d64a2410a43938956022c2309289069e072c762915b218a59141c944ab811605e40e58553156511a60bc808b0396253a230c08b02f2072c3e9443d8cda1a4cb9980ed001d08560bc81cb190d022e045836308c21d74006821531b9022e23083630cee003410a81790396022c234825d04c6095c255896f087610f45a78a1d0d321ddc30c8a59102a21340dd9164943b072c2b3964306ce06024b7c55108c112ae21a8a6a81170d8c33b800d042a022c234c1790396467a230c363001a08540bc81cb28fe11842559591282201d4c5481f304ba095c2348ba1136a075c4b7884c88d358642348a1c895705e40e5849288c30d8c10a8179039607cc33b800d0117097412b8a5b04ce60f4045829108c212aa4f3c9e71f8529ae0768a5f08d25cca0c0d16520da060488f4a5f886a12da51ec4691519187e36386c90d22187a05cd8bf08124b1405c494f947a253a52dc6930d2a159a399c71b2d1a1cca292c3dd273a149252ac3630fa529462a6867530f927d6c6b952884771a5c11d9628881f103c4fa4a438a5654ea520c70f083200e43a24a3fa396423c16c9184947b28f4cd490f6947b06140c88f448fa70d3c3e94a3781062ad47ab8193207d060e0c18d1c8e6f2ae439b4a2fa7c21412504c54d3349229e29593e29077190c453442b8e9603ac00688b2870710ac1c146bd81da20ea207ca09031e61c204ac6bd01290636207818c84cf095c13386569233141c027891894571b9c2814a21a11248b426c920a943b12fca084a11828635b2362c033006a40aa0c6ca1d0d8a051c8074183831a3c940c19020831b06340c08f3c906320c4508422ba58208ac221807127f108aec39822b08850a36075828d2e65286e1e983d923ed083e2d1820e8c1318246384a11952e454a505cda11c81282680c8185205927feb7a94112b225bbcc6e49f784922442418c831030a063c80f4831a1da062481a4825906220924fad10920ae06048a349e79f1606047d64137a82204bcac881368a4b0f7429249d384a610f24c4c9892775273601e82592ef50bde34b952f056219a417b8d9e8db31a4436c47b18f62676a4dec69508121d2c355800d153e4f2a4dbc5e30e8526ceafd8ce488eb128423a49b1b23a2422222c4ad0cd611124d5c2b10d2e67e24d3c70517e1256e33f895a9337))) (q (ReplayFast.packedGroup 6 0x3a840028061009e013402585a31dee383c5568a0d1dc100260028061009e012c37885a10b4622ec29f8e0b1466289451485e71e01000e00480010032000cb7d80108013000400285a10b4624ec49989231252002437d94c30e3a179c285968e8023001c0008005020a41cc0c540099d420014030804f009616842d1890d1266248c49485e71ad1000e00380050002018403180df020a0024b898011000500260028061009e012c2d085a31d425c4450f82ed1ad1001e002800100c2013c026804b0de2168c00388bb0012161c70583a68013000400386f11176017c03180050a7a165a003c00500020184027804d00c615ec2be8205001234d401b813f1e123b0c12d800714d100de2be8005000201842bd8063040a002469a804f009a096409f40099d420014030804f009616842d18a2d15162a846e08d6880033c0c000863d0dca0022008c0050de6022c0c9825b0601000600081cb0002001408280052792027a004c7630002154a001c0050c8a18f43618461000a191431e86c32d990006000857d1e0500060ff800d14b600040448002800300dc00180e90c8a15fc3bc82ef0de2140c00496c9000a00041c786f325620bf40088e4500a90026001857f1a66002201bc037000502260ab92a4806f03a412e92b10021002637885030de6168c2d281150012292c1e58e0b143a00041c7837f1919001e72b81911b75000e52d80371cc200dc00380891846001c01b96c9000a191431e80030d825b3472b8ec3030a38d2001c007006e0224b7a82cf0b42169c12d83d70006193c17d80050b46186445f81288113193c31e80111cd609aa01bc00701121bcc13c8801000a02c412d830101be11741f4815f006e059a06fc0050c8a18f40e140b1800a000432285a10c7a168c363861914d234d477a8df309b22c9a044c0070112096c05886f304b60c0411040b18de60c04001827105f6001432785a10b46169c30c8037117e1fac0944089800a00041c786450b4218f42d186c70c3234d4044837f000a16842d18cfc811300142d185a10c8a18f43638619142a3a6201bc005037d001e52d8007155239846118011800a19142d0863d0b461b1c30c8d352e122052003c55502f2097420a827105f615b40028001071e19142d0863d0b461b1c30c8d35102a5c2406f8011061e001c01b80451512213c7424037800a168c2d086450c7a1b1c30c8d350162000401b80591066126c77640118de21bcc08a800919ad00160448011000902260f38ea1009e012c002808900020e3c4868e0b029615fc2c28b95031d079e00281e700233094008824f047a052a127c0111a42001211ec0050b063bea0f3d3f7000a004437289dd0e89004600893f68297072c00240118dca1d1448f8005800a0044682413f80020e3c2d085a31532052a002c011000a079c735863d0dca1d8c39f808900020e3c2d08ec3153204fa0f3c33303ce0014ae580110e7e088631e86e50ec600041c785a11d8637d47388a9906a20b6c60e4203aa462c9a0f3c0111cae1b9437886f31d860db4529418f800216840c7401180223bf201fcb2716b60e6c5804011800a00e4372801102c22aa4101803e807314ac01c403f8a720fd43a140118dca004411081e7007d088601f8001071e193431e825d0886080c2a841678002395c7768e711bea38d4757822105a65d4201fd6cf0023001404485a30b4a1b940b3873f047a093c2c383f1002200e4d1b8289007e24a448d81bb1aad0a26bee873f01be348a127c0050e7e037c0448001071e191432685a10c7a168c2d385a50d82080c01c824f346e0a645ac8b5b155a34d4c29828904ba5f8c2218c391dd90a6600093ad1ce108f6002823d0b0e00e41f88a48849f1cfc06f8089049d08f610185a30b4a001401c9a370e7e037c0448001071e168411e825d05322ab454c8b58849f00041c785a115322d3211ec0050e7e191431e86c1011200041c785a11a6a2d445ad81bb14f9080e0ff800482bf0f341448e54827f0d445af40df80020e3c37886eb0b421b9411a82eb0785001677e800d000a154a058c0b11c92037c71e400598220014101815f0dca1d0412784f7027e08f419d890a8407022400085a10c7a168c372857d0e824e9c127813f28d6056487c84ad06d2080c7058af916660e6c58e415f8dca1d141fe800502be093e24080890b4218f42d186e50e824e9c2f1813f047a51ac87c84ad126e24a4750890d11fe23ec39283b5042b0fec127418f9246241c1cd88fa800b1b943a289fd000904a673884d31d0d00162b6800527ee19142d0863d0b460ff413c818f04b61b1c094946a831f063c2b686f3060208521fec7270ada395c00089991ded0f5e73f8a1a879b011c0208dca85f700041eb83d91dc90a66375804d05120c3c4814271ae3a5c82002c0011dee0f64044872700023bdc7768df5000a36ea10ac0890e4e000401b838f0b423bdc1bf8e571ce237d41ec814d15c2241459180b103c64e5a0c7d533031d076e6758c971a121eac66e418f801a0d8a094d47d079a02243938001071e3bdc1bf8ee11bea2744707408994d602240c781db04e2076c0c7812901122134537976b13a5076e044818f02c204a41f8884d007214e20c7c12903b6064c40097dd1d7639340c78dee83cf04fc3a141db8112213409483f10072079c52482150de6) (q (ReplayFast.packedGroup 6 0x1534ca9823d09072bdc2639419115a2bd4230c5d50eb508f6ca9823d089b131cc6d9419115a1d6c2ea83a7a94e2b7a11ecb270cbe50644568b090eb6175436d85188327005c0c983a7047a2c7c5a594a715ca672c38684d5168e1b645a1859f0e421a1431994790eb6130c26299b50fee1a5ca978b2f0afa12cc9fc8500847b005c0c983a70a9a529c0c7c173031e1134a94885d10b64dbc46c885506961aac1a6823c889b05cc57b99d107fe53fc42a418f831e2c1a1d3c17902da06dc87390f306ce15f43fb4301857e047c0db9358847b55bc57741c5836e12220c9c0170326117400b854d02f21d2c2b681c515f62d1458f94a715ca672c26a87c9168e2cbc3878bc9148627fc1808597070a0fcc186968904790c062be8559067a2c342428a34838b07145938b0131b6529c57641c5b472234c9858173090644cca9496bd163a156458441c3836e0d3ca1b41938a9a0f2c5838b4b031f2cb4c6d99d682a70afca1d40578e362eaa00bc05705a615f499e817906fe0b4c02b857d070a063c7309419115a509c2cd857d0ef219eca5c8481038a15542178435150e054c5a48ad916322cacc45801682a7064c0a981c3168a05cc3df41c38cba17b4b3a81c282a72b54563835102a507165b888150cba0c020c7c77d031e54cc18681c4831f03cc3d04057831e015c5a4837f85a615f417443118eea4de214bc725114907161b1836a8337509c14b8644831f0b4c230805705a615f40c78555086a066c0e28b4516962d1c6c981c2838b0b4c2be8057031e155421a819b085e071409b8179233d07160e2849d09020c441bf8cad102a0d7422643119ab632cc6af865d0d02664446488850d5e178c2fa83a6833712a425784810576066c5a28b4b0cba0c444648885338a178c234c8e90e91066e25784a9057604dc24e88e92f8e1d2445381390c120f14982919e831f015c169857d0aaa12741748b45165e2c7c5a58b0d0cba1c14a63941280af0b4c23086f7031e2dd4169857d0ada2db433f819b09c6155420a842f093a12bc254843516562c644c4805709562dc20cdcb3b033632f424e8b18831f0b4c0c78461895a15520c7c6f705a615f42b6818f0aaa1054217849d095e12a421a87a708c211a45938ba7161111862718727057604dc02bd17924623e04846920f00ae028e051884a831f1bdc1698555093a1e9c0c7875912a211823d3cb2d16362fbc5b747599612548c585471982e64a7a37bc2d30aaa12bc24e857d086a0b940b78e6111c644ca000c0012c5d19c600086708d7b000435e429180020a4205cc001017110f6000843c8b9b00042e642678002099a379c001124d1bc600087588b9300042e445bb800216ea178c00105e11bae0008aae89db000427644538002114a372c0012ef1195e00097328cab000453b464f80022a7a326c0011529095600082548c8b00044b2433d80020cf2185c00106150b2600082c8832b00040ca463d80025792305c001255103f600080fc8c07000445940b3800202ca2f4c00131b9178600096428b4f0004c0c45a580025f62231c00108c50a3e000828e8223000408845a380025dba2d0c0012c8d0c5600083148a8b0004b22431980020c6229fc0012ca514c600095ae886f000421b40938002024a083c001020d148600092b889ef000432b44d380021bda255c2bb026d11e632e99c485df39841c242d38aaa11741698b4905de165c2ae855b161a2cbc1a888ad159a1a3c05b82e3168a1a4c22799f90bc60a849e187d70faa4b9492f8785116e495c992895f16862b945a088e7168d0bbe58f8b4b06a254fc4609239265a4c8c99d8b0d1686546459742d388ba0b4c23c8b2b098e165c2ae82ef163111e622e82d309a6165c2ad8479349212aa269c55d0b2d12ae1a88173115a4a6cc688ac688f32c2458e840309920d440b9988f0c564a7a169c45d05a62dd4cb08b2a85a74b341694469898e53249c188d30511118659b8ba716150b4e22e82d316e664044af42d385a6555222ec179329d10ae09d891887fb1c8449243f199c617a467243d782de15121e6c66b2a190f2e0db8179323e43da04bc09710ee110a1d3d5151a990e0e42d88d92add0dfe33f865d06ba4dfc3ab436d86c644521b4c96d06236644aff89a686032d1c17dc35112790bbe2ea88ad15b1064e0c98b6285db2c9c3d38b1c85a70afca998af2851b000434a86430caa0a3214cc69733a90a36234847885134cb458b42878e3a0ca42f9873084f305bca724271804e00ea135c8e109b22a02130c16f231a5af42a383ff1869093e6ad816f036e3852126c1b71ca508f688f91ef22ca4794479906c84430a4c18e419b96922c140cd8b3a81cb00040728310841705e452a4205818601fa0ffc317335e0d9a0d1c0010345079e000852083934bc4c6041c3b3221c1437d8b28837f180c8b141a384c20a320c9c2e315a506460009776831f19fc3458b1483171ba43a2418595862b2c26b8ad882cf000439d833c82bf0d34d1a414b8d1a1ec209fc585147904a65218a40822b1afc30540df86a24972058c34d0345023634192d080c302341c140558d3a082a01bd2e9285a4d02008c287175100361a985e080131b9c12640078e2a29ea002c66312e1000e62585e91899000677e800100be000c02e81c9000a0002001c00d0002001c0018008800b) (ReplayFast.packedGroup 6 0x1bde29a86f71256504237bda11095a113c29597c90dee16242bd85330a6a669c12f907304711bde59d8b7516322d24adf895c8de71a843bd46e18d461a7496046d389da0b144c746cf807249b2361d771190d196622580b7076a4c5480082651ff50efe0b98403077d18be29580668be3005c2c940158ab6005214fc1d7053e12621d8d2e322ba550a161d2bb0b0a25543604281820e2632112d3d50dc906ae1a882810e2506a638d897b12fe2b94ce581b702da34ac5bb85e117d21a2ccb298ff24e6235c46c86e1057a0b0c112887d0f820c8c19581a9035604cc06898ad18060ec415599b71ad90ec61d885f12b411896a6b9a2a86ff15fc2bd837e8baf012c9f8459b9302676a22cc45910523332265c0fd05f9126626584988b2324aca2895330c2a5962298c1610fba242224cc49917e6529c67b4509807254ca24cc34d09320d3415f850919225a5466985d719c1142628487f510b626d4b5e8ce08a135aec5904499893233e2265d80505f63382100c35104821ebc36786d3320a0802209c3510825126e96a881886af0d5c630849b294e2f5a24dcaf90936318c622837918ad126e0068c57134a22b4a0c8b83186a126c0d7435786ae318c3a788ad0995137600b859886af2be41ab84dc8833005c2c8400d801a317c2988c6308321422298caf9069e13762a58c56801b003426e8c62801b0034284c8ad1705137662c871b0e4e1444a68400d89ba072c00644dd98ba0a94c1d8af8801b09d4006933d0b9a2be220cc275001b003426542839132005a006cb83001a317435586d905060d2c62d8c630e420d843198bd6801b1c3c152800d18c6019ca99874517ae0c8c9e2400d854a1c3c26e8659083231141b08af918ae00345eb44dd8e1e560434182412bae4da41b98895064626dcc2e42838d560d2c141830518b205e40dd967118ad132e6308b8304822be441b8c4489370d3c57c4283915a2e0ca0c8c35134a315c0d7c4030d1e02dcaab824102e61ef420387f30fea4e0406d87d910521f042658283334253f40d7821907a22842207c71b2ade56749da43df8d223b3c5d686c2873f524497a854d33f21c5412e86ca86d3167c3928843116d0c7e0dd895885db03d45678acd039605e40b98850830b132439540f59592061456d8ac506a20bb456584c528322b1c07a8acc830b2b141a882ed15961d6cb34872326760614c7e88d511a62b544388785264a2b4430d950b15ae178c94b8ac885db2b14566817305da037c56d42ed959a2b14cee8ad50cba0bea15ac681110d09fe5a2854b16dd093e1938732849b0d5c0b891108477092c18f420b90760a6a101c6c92f122ef20d6c57b002d01960bc83848023004411d80170a561d3c0bc806506660d8cac881ad00ce082c3e9824e835b08ec00b8065066656443a783630e7a05e400885350a5615ec28482030c4a1d34a0c86e5049a222c3f040658e9e005c2aa80110a6a14cc29585870af601941b181ad00ce0d9c1a891cc835b08ec00b874f0af6161c29585330a6a00442aa817900ca56441b187270ada14241018625283252e41cf8013035a093656a862f168906b620a8727081e1f8441895d90876279c02080d3049a20940d6822909360f7c417866113f6053c817811d0569093639c8d5106d50196126874d06ce1c5c95f89b1027a098c0fb802907520192126c0fd0499080e10186f6849f0b8c56d424d814a0b1449585310de61b9444f8367058e52e457e40118476005c29a85330a56161c2bd88ad0e9e05e4008833306c65644127820b8e9e0d8c0bc820b0fa609fc176401182f21d3c2aa88ad049a00441b19591049f093c32e87d305f62d2a127cb6f1ab6320cc364011915a1d3ccec81790a160b14008824f0cba166c38299ef0ea6231c41c84db09ba0e3c08b80650bee5142127c24f16dd093612688af05d909364568705049a5644105827f84fe0da2105c74f04161b6a126c8ad0e9e24ac2f18011049a19fc9798e5906de3ac2126c24d0db5004607e80a5058a24ac29886f30dca17dc008462f8482503a312cd1116de2f341ab82410cce356a101c62f0c4a080a317c7db166d18960b799850c4a18bc43d46f79a3e2d145d883570e4664c493087708db72dbc59b8b272a462d122cdc2fb19d908ee11d86050b3617be336950c8b37161c234c4b5096611a2298c0a50dca4afa008c011063908ee00b857b267a14d4299852b0b0e1d3c2aa866b047608e40fec17b0d92185c39c873f0dca0d9c0fe4519876a27ba280c4c5108912ae6768ce5188e2fc434287210cca35f2241c6650cc23192230d1ed23c61364835445d8dba2302226c2e3172d0ad65ce980f17ed08f634d94bd290a0f04ac384cf117100be0b98705057e0d543a9802f118218dca96419790b62364d1c4193867a1d1200bc017032608f4cee86930cd2065c22e8b1f165e11345a3850f283222b48248b0d0eb60ad4cfb444d802e065c22e8b1f032608f4cee8b2f098a153457d86690d2605e43a5870f267a41244a287410e8a079c2be8b413282178c18686c70bde14c41354197802e064c2a681970906005c0c9823d032e67742268b1d283222b426484611611065e00b874b0a9a064c11e843d02f20d3cc5a87b3032e045c8cf423d8a9a08f422e8b4515f650644568b0d0eb6122612082a52a0a1e244509338847b))))) (q (q (q (ReplayFast.packedGroup 6 0x228c9588d650afe66cc071805b27be54cc27e830d012a43a4619409580a22bd41bc8bd280bb017c00086050a5600742aa805d012a31fc6298c410e4212f204ac01d0aaa14ac02e805f000218141178095012e2bfc3ff8af4812f09441fe8c3a812b30cc1288af680c3128c4f6405f803a6774000822f18f6017c645866118aa14ac2aa8b0700ba310c1ae89da80bf0074cee800118aa08bc30a83ad009e1814295817b0e1e19a46cf8a43002e079c45192b11aca15fccd980e300b64f7c621803d89fa0142000c6170c2a013c01e870f1b3e290ccee852b002e15fc30288a333664f7c18695330cd235940b1975b0002007411783ad02f226ec0b7818e807b00742aa803d009e18542958363014a0aec336874500da12d415c82eb0b3220ec952826c807b00742aa852b00ba185402786050c2e00f402f859900c203bc46f88a3309a002437481570a0a15041e2406190760184074994680c320ec057994680bf14ac027803d02f200742aa805f00ba185c25a89370b0a030c09c845e807b008c0bc801d0aaa08bc30a804f0c2e14ac0bd803d096a1afc35d86b50576195c0fc8268807b14ac02e86050c2a00941e2804f0b3201840b1803c80c3185430b89492eb6613407182f51076026202fc52b00ba185430b86051112164c49893de80bb128ccde4001845e18142f199dd00be1564000857f1b3e01746b08d4d169633b41ae89e880bb178c030809500ba32a422b8cb0812b354c22b8d4680bb1a2c390805d168224746a5406199d62c7c1ae83f080bb178c02e4001809e14ac26e805f0ab2013c30a86050bc608bccee852b003a05ec24084b50afa0aec6cf8061012a28bc1d793f9000208fc04b80eb1aaa35846a68cb30d0e19944ba40eb81d632a41888caa81d70fec3458455104e4dcc97285610f22351a04bcce519da323c3908214812b0eb4651997719d612c4255406180be15f46cf804f0c2e24dc2958615096a0aec00e822f075a1814cee93d502aa1be4cbb84ab19d5017e02786150c2e14ac00e805f0e1e28ac2f889311321017e00e822f0c2a0eb402786170c0a14ac0bd874513be016c267805f13ba237cb1c80090aaa038c33499b30d8e4f7c34b830d08c2323ccd18b9680bf013c29585f080b714ac26983090a05013e00e822f0bc614ac2eb99dd00b6012c027850509861564302805f133a26e44d7872132e5017e295801d33ba08bc2f1805b0096013c28284c30c0a017ca0d885910b621cc46c932314064de4541405f948e29344f9805d8f9a4c8a02dc9c91432299c2008a9c809b102434a86eb279500f60ab93e127a5007602e804d003a00f430685e3095a0f3433597c902f6016c031850b0a5603f405c86cb002215ec0ed82e516ea2cec58c850116cd016e02e804d003a00f430a86170c1a12b41e6805f0b12018403c88e902ae18740c5831b00b618fc1b3405b895a67e402d86972f1e00ac663406180be1624a99801d007a1834256866b01de20ec02d974704d9017e00e803d0c2a1834256866b0339017600e803d0c2a1834256866b2f924cf402e80630afe067202ec693003a00f430688990d950136026805380be01740e3404d80be013400f804b003a00f430684ad0cd6025c029831d0d965e3c2958739058a50442bd809504be018204bc049003a12b45278a570036007c025803d0c1a19acbe4841502f61a9c2b687270e7e1cec19985970bd25e3c04b818d088605d41fc84e30ab603ac0c185250bb503ae49d8915120e14544a1406194ae0134025803d0c1a178c25683cd2f920c7415e80ea803b018452b804f0096007401e84ad02f61fdc09880530b2e05d42ad850506ce12520bac73b0036007c26885a3209215aa098c06114ae013400d801f0092012c00e803d0c1a178c25683cd2f9205ec295978901fa5ba418e82bd10ee03ac098857b00fd04c625698630fde0974cfc40eb927624344948923120e23fc381836880c300f4be484ad003a185c03080630a5601b407599f90d261a5c1e681fc80c70b4c2cc4061af9223ac47282d2803b00f430a861701d226ac03099f90d260074472807911d2055c0c58367063501460288f9109b2486200ec9ab00c267e401e860d095a007c00e85892f1e618a00ec019003a12b44d58061107603a401e860d2f9254cc02996d706c622f2030c03d0c2a185c03088df00be6132030c03d0d6e0a8407481b10c2a185c2f184ad079a5f240bd86e70dd2029439c873b04ba04c402980790ce2055c37582f10c3a00ec9fc806103f660549e98c9b10ca076c031824d172e0934ca88c8e80c702941768ae116121a3c1d840538096013430e403d895a19accd3864100a6111421f803d00c6007c1d4825b0e22147201ed9a7095a1904029844501d600f415b88e525621d2201ed9a7095a190402984450cd610fc2cc8175003e5ba412d803c82eb669c25680530b3214d4299823880a705d43a4805300be058c00b405382ea669c15c8053119e1b9c0e38e8f002d014ecd38175095a0ae4d08844f0ad6014a0bac57b0a6614d4295850b095a19ac3608697334e68441e697c9094a03ac1168175047228e44b489e30cb22a920bac5890af614ac13280110d5a05d483987a4894b16242bd9a11095a0f3429582650a6619ac36099a72c7a1bdc008801f009a1ab41d4803d04b212940bac1751251) (ReplayFast.packedGroup 6 0xafc1a687cf0c2106762f185ed136502561e08559012a0674283424f8bc657ec17640958ab2025207ac24f165a67742ad852b165252e45929441164e03d4152993715c20ae4a538b2a857319f41a8887e849f14ac1278b290e36142c0588ae105722cac3a580fd0ee2235443886cd06460d845c842b98e361bec925892c849f14ac594871b0a16178c15c876f049e235459588712486529c570424f8a562ca437d85e305721c6c285876f049e234c57087852a16530c59142b98d0a1a2c592954d161102561e080948127192c32180e701250ade2f082ec839f0d94176412d854a00b2026c5a5093e013409681ce82ef15fc1394019803205da092c01902490ab600c85f0851b006420c428380320b0a11dc019047509ce00c8282802f006400b401180320042134c0190575099600c8608822b006408a425f80320e8a12dc019074108e600c8238818f0064063425580320ab2128c0191b9d093600c84de80130064004424b8032149a11ec019128908c600c975a845f0064139422d8032244210ec01911e1086e00c88e8842b0064472420f80322342105c0191145081e00c88c283fb006445c41f9803222a203cc01900f1076e02680b8801b15b48c6854707fe0032029c705108d0066029801883a7153c8824149a46222d490e4087857e1c6c0d3404b8cc60522024c6970415006e7eb84512321006600d80190092012c04341b98cee1544d0e41adaa761b3c0334095aa9a4c84118869b31ee56243da8095099e14b423a419daa9a4c8411885d70272128411e418f9fba11448d5418d898e123a0c1c6252ead05de33c84f7049627da0bac65f0922259cbab41558a1a48820a7c68b016e11620a1c5a30e8904c626385d4825b0f8c146400595de05b45fc8c073286301c9af812d185a00143b3834b02610016577816d0286306c0968c2d180e053c0eb854d17f22f84c37800510ba4dbc098c8552aae04c4617414f82f22bbc0b6856d029d050e0968c2d0e2a2bbc0b6814317c252440bc81d7029f022c0dc8d3882872bbc0b6812d185a4a441a58c0717f261bc42e936f10aa050c6174149898e0ffca4a4143b1a204c64568b7a825b2bbc1ae853a824b15fc0d6410f82e64a6c0879360821b100c086410f90b65562086c35102e662d446092530e261fd4368980a821722b417641038d220e7a075c1bb31e9032624881f081830a7c24c8b3f131626d4ca189b50181030e191980c818355d41b08ae681331b64456808e812f072c2e64095a65e083a047c0a50e9a412499e8333058a24aca9986150a7e148418e85310a71021e0bb8c8680f705cc57d405f8a8a253a016c02d00be4512034d37d2ead0186235819480bf072c02f802d22890116232949a805b00b40d88179137d00b68da81bb00f646bc01684e309fe46a473090550066021c1e98047009601840d880450f265eb403483b2810f037406a80cf235a3d7c1b88fde808b00b427d8e9f008a466410d822913f246dc28d831480d3005c8d94045805a13ec74f8159067a0c3c18480a5230e08748db85c92ed900b604a8e9f027a01d401691ad00d211ac0ca857d236500b604a813d00f600b40128069235e15bc06e81592ebe4154019806d00c206c4ba080c101861a8c2258471008a0c5c5314045a352011c0e68275235e0f7474f918704361e3c90287d10d4e081c6c089d92d8900b68ce807b235e0f7406e8095027a0564baf9055006601b40258061062e461c10d80450f1e1bbc3e8879b005a01a67ef81a102f2441a016c02d010e023c7af80692e2e441a016c0c1005a09d40e9409580f646bc02581b10216441c0d08fdf233a025423591ad0ade0c3426e810300523a7c2d08499053e6864388978f0e910256085910703423f7c0d8810317f64154087810d01ee0084014807b235e012c74f80c3019201c407391ad0ade0f7404a84e32e8a46ccd0c80170752203414f4095809622b426e856880f701840d88095236a46748cc97612e9a13d4883802102060c5c0d0905517f6461c10d8fdf008a025c03d80c9115a15a42bd91b280f700cc74f847308d611c423791ad23520f4403d83990f52466cba8825522f9025e06580dd018611ac8d64095861a4672030ce9f02a2053c0a18149235e466485e905502065d7c184812d09e2134a02fd1b50afe46ca02ec0f92bee0b64092405b88423e8a027cb03069e016c62f804f11a60d1c635405b99b63142027c77326464cb43468c7d187e4cbc5c2400f896a003a00fc60d10d21c4400e93f3074a41ec00f85bf11c9000629580010e92016c0b1804f309a1b2202dc52b0002233c3738e8f09ba013e2958001119e1b9c7478468807b000446780a5179208bccee801d007a31ec62a8c8b17ca013c3308061188631bc1ad89da807b000446786e70a563a3c3a4805b077a00f42f7405b8002233c05286f9179208bc00e805b1af231b463f8c531bc22f8a02dc351320e319c241888c809f0004cee801d139214ac3a48d31000214ac3a486c9096600f625a88e88003000400e99dd00ba31bc3028c670d0a1c846238afb007a2474636403d8002007402e8c47045e18541d6804f0c0a14ac0bd870f0cd2367c521801703ce228c9588d650afe66cc071805b27be00f461b405d800200741178615075a013c302852b02f6017c02e870f0cd2367c521801703ce)) (q (ReplayFast.packedGroup 6 0xd3424740e781ce529c0bb871b093219fcb5988d50fc621c40af8ae13456178c2fa8b23034f4b9c0ef98b682ef529c24c8b2902bf022c0e092d681cf000ccf9815f01ce00120afc0030a9a51fccf9856d01ce25dc4b98bf52cb616bc677845b05520a9c19583dd15c2616c274819c81cf000c073834d02be2e7c31997570e4223149b78d072a32236c9968c9482bf1d2c2f08c95033a13a459440e7ad6a236c93897ff2d6a234c92f83270e0216c42f685e3059e2c94afd99d124ae0bb201ec1b72d6a48eca9e40038006234c07382bb18a5000e001803d34723152086c52b0519039e15c803d8006039c01e8067021a12642888528821b5064619819d007a057c62240e7800600f403380e718a654ec19188ad00062e04c0681cc81cf039c24c94191866000c086819c81cf06ec2b6874f0396155c8bb403d81ce112c01e84990ab6000cc179a2d170104ce2ad87790c7614ac18280173439039eb4a8c32807b000c01e8c330916067420188fd15ed02ae1829170807b00f43dd8b80810f039c32a403d80060a9413a81bb0ada1a9cb4a802d186612dcb024003800604cc24c803d1702313c0dd808717aa5d5c9b788cd0156314c0dc98f518a102ae1a68217064e4c940558c50810f000c099803d010e313c99e808f034d04ce6278003007a2e04cee8c45283230cc497819c800731540998c550006313c01e8b8118aa021c62687210d5605dc1b08bd482ef1aac1a58632807b021c626803d188a06744568c550d0a2bdc0b79984815708f4625403d989e02ac0e2803d057a314c1418176838b02ac6278c5100063154cee81c5057b19a4c9f41c598a60d4418c84c3033a1cac460957a834f025c57b40ab815605de4568c5481572f540438c4d0d0a1c8415f834d313e2bda043cc4f010e05dc0d380ab33ba021c99e808b15ed02ae5ea808718a2071462a866d0156312ccc4860118a664ec1c085c5064e0d6c300937b32fe56dc12c91b88157071462a808718a2311438f8bd501562e0415f97570fe23504264819c838b2f540438c51038a2bda0bbcc4f010e05dc0d3c00318a905de0d38c53014a021c3489307267a1d4457b81770209069e0d382b9850631520d3c0a50bb2312c162860b09862ecc0ce415f899222b42ea8b80810f181436c8c5302be31540d3803d283206746228c330806021c0b982bf06aa5afcb4e41a782be315499e86d918a62e3c1c08869189618140d38bd50cc2603c76b8b80834f2e3c30280a509c21d0c279961b250e0cec447415f8db204ce1418c52810f24ac5ea40038266000c2f181a7189a57ec0af8b8118a623dc32e8661010d069e099800318a2179c2f680879896021c627415f98a2057c09980030bc61c6cafd8b810c660732099c15f0265000e628871b10e268ac5ea81a7010e312c15c8c5306a2198400188f717010ae662888710e3668ac0e6d4a717a9069e6288c4f129a529c629415f869e2bda099c7f111aa0cb2001c9a3133e1a9c0438c4b18a202c45ea82c50dfa1c6c4388731064604cc62980030c723984c56413398a2021c62586fd0e3621c4398832326ea268c4cf86a701622f540af86df058a1d2c0d38c4d13c20734c5683af09fa04cc2758c44834f4c8c469925f10aa06720afc6fd0e36069c3168c5309861d2c27640b18dfa1c6c1a682bf064e057c058863325920ae40a887fb1162078c1b99a2b01b617e41554087857a1be405287150e222f546298c51069a021a15ec2bd0bb2313215ec19d26460af462987db15ed0af646982bba4be529c5ea96bb15ed0a0e966819c842f06ec1ba85170ff9067616c82bd19da06746738217058633aa0cec21719d619b415e8ced0d26677466882bb19d24cf4169819d014a05e41418c0b163d067610b836303390af62128217842e33a415e8ced05b20bd467386d90002339458f8cd10d0a27144bc42f5857a33b40ce834b12f20afc58f816d06850b6624c8b1f038205b4aa942bd915a2e5c10b8ce9057a12640dd8305163e05e4ca642bd842e33a4182819d06965064647868f016e25e41b082bf0466166c13982a50d26339a10bcb1f033a085c1b08bf0842f06741a581c3864e06dcb0696ba833b070c675819d1e0d070e1a891dd033b067467481c319da102c9368cea8387067467481c324da33ac1a8874d05b24cf411e8ce30e06198499288c910e6553c5cb8217333a2fc415e9533014a14842c842d999ce0b0e17182c28387067467482d319d60c1458f817903850b4e008857f267a51042268ce6858722b45cb419d85862e5c16c956f11a61e144af8ceb163e1c6c1618b9711aa234c438925f05a6339c0ce9a2b12f10b4e3348763014a5aec5f842c3858633b417a830885870b0c24c82d3267a2c7c0bc857f03850c26346871b06be18cc4bc8cea85eb0d3c58f42c385860b4e67382a506110b0e1618bf1014a15b43a8855285870eecc7a42bb85a60aec39384e3058614dc2fe835123b50b0e3a69419115a323c5cb80b706a23f9ca30958b00be2c7a15dc40b19da0b0c17a8365172e0d441879419267a323c15d8c470cca1174922430f89c61bec24c85fd17850aee2058ced06ca2e5c34982bb33f20a84184d83b163d0aee39382ba85eb0b0c205904919d90b0e67382c3033a253416cc8ad19d90b4e2058cec85872e5c37d81ab19cd0aee0828b1e8573) (q (ReplayFast.packedGroup 6 0x2cba061d4a701862b8a0b8cb3905da1dac0b89937037f529c57140c380ce030ca9d417196762cf40b881b5915a2cf20b8c1b50f0a225c17697b502e22cd20dac65d06a25d520b8c69905da64dc3f28ae3294e2cea0a6d4a716760d4458e87051b3502760bc991f1c6d02162c5801680d74c94460928131a2231c43888c910e61c0c330999d04821a242f382870f2e2754c12808506fa0792034cc1f28fe30c2031cd8328fe3662026c2b1048e65a2017c02f02f205bc04e8035009a67641b180691c424444256812500c60edc0a6901a809b00bc0bc816f013a00d4026854d073e1a5c1b3911a809b16a401a809d005e05bc026808b039605e4146404d82f20074034874b009a01aa034d9d90aa60d8c888402f810200d404e802f15e60d340b888c100d24c945ba406995e626f417b8b1b05da01a49dd417195e60d34c5a402f95e6027404084c70b5223bc01a859d16e600bc3a58171076606d49999281281a5d5c15b8b1a836b0c9c3ef8835116262dc26d85ad0d9905c61a684ad02061fdc5b482ed0e3a123a017caf316ea1984017414d8102047c5e3844117d9018eac88a6d00c5046e30c92348233100c15a409d82f205cc0408035013a0464297836c823302840278c2a814305cc4fa409d810200d45798b6f0cb6013c0178b74810300d42d48081165a345c04e804f1a2102763a581b7013a15344d582f11746101c64c409d809a0edc0df408197fa0d5433082bf0e1605cca4b4035813a088c08c85ad023620d401a8c55160e131c4f24035823620d440d809d023216b411181e30b5600d415f870b07fe05c4263842313ca1f140a684db083e036416d83e112821e343cc971701420204bfc4171965a05c414e96ba823706d408d8222836b088c0da9333323e61ba0dad2812666315458387c30c6e090a08cc1e10c6e046499981b518aa2c1c121c4c7324106d608c82233476046e5968353050904660f08243048a18ac11182bf013a1c2c43687b30fbe0a242dc896b2a4e0e5c1c88b2d142e05c41a982e105ba046c08c82290f0206d43c141e1844607842638003165a05c43e1829d8fea216c9c841e183c2088c43682892a4e2cb4c34937d0f850a263ef82bf18aa2c1c1a982f883c3088c94087c3160e088c94087c326664994596409d8512000c1118b2d06a605c415f86631426285c38598b5036e21b43d993590b6616d40cc811b02320e5c1c881e103c6027439442898446100458387ed06b262d43d9422384462f920a6c4c707361f140a684da8447198c5fe839b07fe264c4cb859d24ca1004a3a9a3b10b2215c42d85e304460f8440f88391196107c21187c5090203640a6878d25462274d0586a90cf630ac13494c3186109a633486c08097164c2ca850b0902012a09cc1c700ea04e49ef404d809a159a12fc6ff0e021bf45fa4217ab2229b400b42098e9e155a0f8d37714ba218a0d4c26900ea097a043c6690de2021c36340e782f206dc0b79133226215fc87b4097812e4cf2027c41503e2013ca5397c9042e039c38d829d0351039e0028d9d3471013e0f894a72f92105410b804f01ce2bbc5a3828911a6497c1a6885481cf5ad4469930b01ce1354c438ae483bb08240ee425784ae58ca153c257086d0a7633f876d01cd06a63a5803d035107c63538415009e07c4a5381cb0ace05e4919829d226645e43d289b52b22261214eca5f097e504417241f1882a013c10b94a7018268e4469930b24be0a74586848b03e10a7614e99d110a90a7626393bb0a862b7c31b8340842f013c0bc991f042e072c2b3828d9a5a43ca10bc54d03ab647cd17406b839606dc03541bf8396159c035c1790819013e011806b009e1d2c2f081cb037e2d5c6968d4502de0d9caae41bf809e1d2c2f0836702f2647c18f406b8046013c3a585e10cee06fc38783671156075417680c12a82521c0dd806a83ab072c387874b050205e40c041bf809e1d2c2f08367071a0a7a027c04f25e901aed1088da809f1d2c528840908a61a6c12e849d0a9a5f24353947f0c32344a011d4a700462c1c56e834d0a962bea011c04f0d4e19dc3a596f500d61ba4387871525de5b04c0d92b1004606fcc1f81d502f21cda0dfc3671eda1d744164023ad824ac42a295df015e195c10b802300421a6c1b38321037e056409e8559011501ae02786770e9601ac2a2821706ce0a74aef92b111ba0564146429d8a8a01b4074828d0223044443b428d91ba06fcba1863c842f1a8c32b82af053a0a0a035c04f2dea01ac3518179042e467a141c6a310f1085e0b192b1309a038c14e99ae80d70d9c0bc806a809f013c38782830ada19dca1a404f850615b4a538217009e022c2b685512465013e027871b0cfe2b7403d88408507085c14180c10cfe19dca538bdb007a075c094828c8507085c14194a7000665845ec4283869a085c33f8283054e2c0c0018a430f922be2153c54b138a0d5c5218c6a851b27141ab428389aa000a10bcb07042e0a0c64494a717ca070e1ac81c2850731d433b874b0e1e04a4d0e812502f208943a285890709085e637856d160e000c2a895f917ca047c1ac8994839b54a42a383ff000507160fe999a838302d443341b989224ddc429936c82ef13545ee40a78dfa17d432d871b11ae2354439888510e221d4b3085b5338a1ac4a3d848d09920f640f180a682bf) (ReplayFast.packedGroup 6 0x1e74af040c986f60f3c1ce40c3828200cc02183d3158103062dd81d12ee211ac21980e4816b1c3c0c9409f839602040db89b52aa102060408b5101d6027c05a88c10e261c1424c40b581d663e459f409f86a203aa040c09f05da02044568b56810303ac0408b3e813f02ac04f84e301d60d4448b933d0abe2cfc0d78b0e815703ac1a88b570a962cfa04fc0eb1662027c5ab88f709ae19845738b4d0c360a7a04fc0c1013e08f45a680ab0e9a02941629533066605fc83d8225099603f418e82c7042502ae0758661301e2b9a040d5650931014e0408d02806f014c05580b5006e1a040da865f01922dd45b89a3911ae2214357933905da178c2f680c2819300dc0da80c9023268e446b88d3110a1e140d984793412178c591950b04862b8208cc0c9016a289c59440c981562cb405a80ab0d4e00dc34081b50cbe682406488c903722ed205ac053006e046405a8b2b26262c7a05ac0370232014c34080b5029e2d9c39085c31691053e5138118816b046401b81b507f6053c176869d016a235cd1c411980a602ac0da80370cbe2dd45968c21341203245b088c90bc6207cccb8a0e8193197c0e49a08815700dc244810a80a700dc1fd81b50cbe1054353874f015605c402980c902ea12dc07581a70b3a2facc528897112a4c2c2a8819d0232151c19f91d4834f1d3c0ba80eb0cbe069c59186d516b21a640e0927a834f1d3c0ba80eb07f6069a0bad29102ea2d0459181ad07921a64a5c99ff024a019c74d8b32835b197cc609459112d05d6c5094a733a207c2064c171015600dc0da865f168e4a445ae81bf1651014e0b880ab006e06d40298b4716524a449dd849b16b9014e0b88037036a10543538175035a014c06441ad83c61da40d6876483c74a440f1417582e24a443a780eb006e05d4591847f16c105d65f598a5165a2e9444a417182e21c540558037036a197c0ba8b5d16522d1c0dfc39b066a5f320bac17502e21d7438a80a50dce0d2c0558037037e07c60d9889724be23b408541bf836a10543538ae9064e471c914864d25de12ea0bac171006e06d40ba8715037e078e5b098a1165906fe38a81ad814a33bc59184d515d105d60b887150df202ac01b8681036a197c3538b5d16522dcc1cd9a390982235c0dc8b6482e35bfc3af84150d4e05c40ba8a851aca005a0bad6ff02e206d40644171ad325bfa055ca05036a1054353805301560326092922a81571d3c07580ab006e06d4064874f01d605c440f817482e3197cbe681ad02e22d820d6c3fb0e9e03ac0d3c68113d605d6433937682e30e6c59640ab8e9e06d420a86a7060a05c40554155860a05c2055c4b701d606ec0554053896e2a140424037806e2c640298b170e1e0554b7f41718c5e005a0aac0371632014c58b815516361054353817104ea0a94016936303c6529c587817515bd05c60298b17006e2c640aa8b1b060a1c3c3a581b5082a1a9c17686a1288206b4139833d02f212dc51a4155836a197c33f9a3911ae22140aa81711625055601b8b19036a68e446b865f110a19fc35785e317822c44a858adf11a6497c1a0863713d5014e029803716322c6ca5381a715bd014e01b8b19115a0bb4c9b83a6806f197c0298b17006e055458d81bf0d06510417641bf80a62c5c0f885f5037e2c420f8c1b500a62c5c32f86af112e1e141a89244837f06d40298b170cbe178c2f6950b16262b7caff88c9037322140b841558df619fc38d94b680a7014c0dc8b1a80a706d420a86a700a612dc5878209039645b2029c155305e0bb40da80531611055601b81b5082a1a9c03381550ef218ec0df858f0b2603c42db84bb0b822c44a298b08837f00442c5922a82ab019c585874f036a105435384b7161e155c0aa8b08806f06d45868037163606fc585855b03e22c3a0dfd41d285e21643838703103e2b7c58897d5071e53820dac1b5090a2c3424281bf16162304999941c837f12141118b1b037e1d3c20a880f090209142ad8990848b1054407848504462c6c2ad81bf0a1614ac58b8aa729722c4a0dac1bf090a06d2121c96d2bfd088e24281b9037d078e182862f03c3005c2cc41bf837e07820d3c71b347223543f188713456178c2fa81a7162107862428adf161a636c58441bf890a529c58c41b992da06d6d048b0882e31abc359824e81d703045aa40c3abf62d9a05ccb61005e2d2a047c0a502fe023a006c00d16760d4412198f9165d02de006814d036a0bb41718b3a801b053459e800d115a030c176400d829a2cf405b8b3901d62cc43a68b370cd21b64355834b03c60bb412081e116162cbc91e81730fea216c0068575017103ae18280eb166e1a4c1398d9e81d70c140338017140902de0a68b3d01d62cdc0b89419115a2c2c05b82ec82e3053459e80eb16622cdc3938171197651040dc8b0b091606ec0e594f5347906e63a685e106ae06e459740eb829a2cf40f182ed03c22c2c1118b3101d606fa111c14d28322cf20f1c1b5029b053459b81e304462cea121c8c12a7e2c72111d2cd165d05360a68ae3069a152c59741e58e020c9c2d841e3a94e1dac57181e305da1a5c0f28b390d56273417b952f16660d5c1fc870b0ba22c720f2c4d51639030e13a80c302e1078e40b8b3c83c30904a538ae32eae1fcc3ec88292a0a0a840be848129fa2cba05bc0b7127e1f54985925f077e)))) (q (q (ReplayFast.packedGroup 6 0x49c02190fc826b059c07180ef01961c9c17681791462049c85b8fd5034a43f2093c21904f63ffc7fc8f8f01863e82091d2b10237046c0f0412182f6079a08dc4b50966086a080c57b0b0e162400082030a6614d411c40278042009c21540f781ee158a07fc07d15e62b94cb08ae080fb01f457040f3993600c203ec0f315c601f456f84c5115a0bb42ea8ae480fb50640e5807d15ca05e4b3840f78cd6076a079d69515be03dc07f8aed15ca01f40408ae101e600141d98d3c81ff03dc040969515be122c572878b15c103deb4a99dd15da00dc56e855b297203dc578854d2f9251fc0028a8f023503decee8aed305e0bb4b4a8ae515be197410040f381ee154c07940f795c2367c07b80ff267a157c572855115be131c2ea82f705d903fe36c8aeb15c22bcc39080ff15be12f457240ff9b3e03ee4de855081ef1b645758ae101022b8c286872501ee534457940f79b3e4cf42a889bd0ac503ce03e934e81d72c1401b8b6c81cb184c128831c81c353e4b4e40d18cda43e40be856a80bb68c40ce4041abf251fc3a584150cee1d9cd0e80eb01e6151412e826300820384b5580e930b261e424b81c7075a055c0ce816f1f6e440487d91212046442c895909d01a20f6402e40e181c245da020c6770ece03cc131825d0e9657e42a280eb01c2687420a947f01ee40e47e591410d8a44e408e811f0082034410f80fb22ce62f4c9a859901c903ee1cd839503d103de07980eb082a51fcc2c849732f103ce0bc8cc101d71054afc8a6d01d5038620a95f903620384075cbb9282204bc03687ac81cb022c91940e182f206c424940dbabf256442cc40d98cca0ffc38c40d5814a06a202ec14500b9034e3a6843c8177105c05d40cf8106179204bd9dd012d033637e8a3a80331bb400c40c984920772060c25f107d02162c380848177038411540a383161ba412587428127447c0c4906c80ab015413282150e91020e0418eff0a89020e04181f2812311b4322809308c5020e6c88cc080c300e43a2404587ea2682021cf5b030e413a019c06f1b2900c601880330182456a019c03101963b140198fe701a6033406891d71ed6466c8ef8585008a010c998813e8087010c16440458d72180c021c4270dd500ce762854500623dac06c91d701d6072a018c03100660ee4b0780428063477c021856d01e601148e9803103964ffa018c0f323b600cc862856d01aa3b1423595d900c23dac1f583f332b600c2022c04301e600cc862804522b64ffcbf380ce808b010c238856d1d8a038cbce88212b265d047b5958b222a024402283e500c1011676291d723ba011437084f708720e02022c0f30066431406a906702824744cad841b01c9010e0218033008a020c1dc4045a3ba477c2bf80da808703cc8ed80d520ce477401990c501f2010c09082cf008a02042bf91de808b03cc0a7404381aa010c8338033026a4312021c0f323b600cc86280d520ce03e40a0804309c6477c27291d30192048c3d480a32e365cd402291d68147477c05d80a322b5032607991db0066431427291d309c60354cad850f01ee03240eb40bb836203cc8ed8033218a13948e991df0772067c2389115239a02eca3040f7a3be04948ee40f381e6477c2bd91dc810703547628545010503ce0e5915b01bb06dc0dd808081b703742a980a50e1e022a06ac0d50066431406d911501ee038c07940f7a3ba035408091de817720ac14980bb005903ce0d28fe681b73f6406a4045808a474206ac0db01aa477406e80a51771035606a80170066477c06a85992fce0ee206ec9870aa5036e88a915b0066067c86240d5a2b600cc862976b019f067c88a40c9a9364b1491f95dd2d5218d2060c0d501b63daa019c03323bd02ee10c918a806700cc051d79b23b900ce7de8032808f0f9c29c4033a2b600ccbb0911502e246e40d0974d1fce4734010874706de00b2019c0332ebe02ec0b891dd239a0c4c17e80dc8067456c06780bb09c613d427f91db23a6054402383d301fe419c0198171237203dc7b580c106de466c8ee80a301921e4c28f884b064a049a064c0fb32b5028e83391db07a63b1420a80a332b610bc21c842923ae119c7f3828f0615028e0a880a30a3d03068ed83d3008e456c0a88ec50ada4ffc8ee836b018203cc7f38415085e5ea48e8995b0f36201406440f3a372419c01991db082203cc8f0945b04521e3cab5885f32b662f44f885a90d4e17fa07bc17101fe13d427f91d322b602ec07b93ff06e247747f397dd0342445207bd06723b60f4c27191dd01ee656c21d80fb8af2005c14f40f7ae8a03dc07d8877222905c618691cc829f477406ec0172d95033e06e80d5019e475c7b583711fcd03fe27d8ec509da4a2205dce610fa61e8c51b40599cc21f4a018c14709ca47448f083d50062010c0b8919b029e0b5478b88070ff2204c05d80ff0b96173c2f9844b231605d402c414f808647848e884e5028e05c48cd850b07aa00c41d7817f10262124291945b0bf61e0c06a814f22b505fe0b8919b07aa00c405d80ff0b96173c2f385eb0896462cab58175ae6e03347f3417187aa00c406b82270f1a1e0cab5880910260b542f380ba829f142c10583f701d6572206dcec501ba036c06791d723363f9cbb98679084e094c231828f01c104662c189ce822b045420885e12d7103ae2c591dc81cb) (q (ReplayFast.packedGroup 6 0x62ca53870f2f92011403780170a6664d4092810d27a21d2c123825500aa08940498d8510d609b2049c70f0e96505c11a96d7121e0f0a02ac03d0cee687405b818b294e1c3cbe4804500de005c299812527a20954123810d0e9657d41128d8510d609b418182df00aa275c05e84e680df04940ce858930b2061c1d6984d038e030c01680e316822bec5a28141054a0e6c23b82ed1306111c1414045826a00f633b818b016e011497a854d007a1b2c4d5839f020609741b398630d920fbc30f82e70066298a022c179294e062c05b874b0312085c0c6817f01c20404123806f10d6024c0c7801714b21864c5484ef008a1a740679640831f529c10b8125033a02dc2c49859075a483a049c25d0346024c018418d8312062c3fb81008313529c05b803d02fe1a9c0c4418b816e0214afc8677343a00f40bf86a7095a06260208188807b57e405b8a0501c2013c0bf804118de31ac01e8bd882ff2d2c0bf80fe81c306740708c0509aa20520c4c9a918ca31bc5ec89ad016231aa0c3c1630e8905460248a3e816f529c05b40ef82da44ca05bd29101de51fc10b834b0a9a054407f818702f21a9cd1c854b11a606740a0925f0f925d5c05b82ed0dc604820c3cb4b160e636c596415182da51fc0bc8125226504860f781c481df03bc0909291069651fc2a6818702a22f7c6028bf7291262ba0a8c18902a206720c4c3790c62000a0c3d47f0a9a2c9c5a280ff31b62c020c2cb651652167c390818c82ff2d1c26a819c82431c54a3f812102030d9c09291f281df51fc0bf8101030e061468880ef1a29061e00280ef185504065b78b7301df183408080ee830b1c54a3f82170a9a05e408f991f030a048464298db1ab506161b3901c82ff1c9ca3f82170e2a19bc0c28d1118562dbc1938179323e05fa0c2d5a528fe085c948834b010a153438a866f296204840c2819d18122d2c3ca8bb6830b02140bc991f06ce0614596800317fa0a146858ba307fe1ecc15f81b70332446420e95da830b06144cd80fe830b1c9c193817f31b62c1a0bfc11f20325cec969805b002d05f601b8b0282ef072c06e917682eb0c34112936b032102662b681bb1b3e05d404c836705ee154204cc09902e603de6cf86ab0cd215b40e581790e1e41ec2a880f7007204a41c9833704b50266355834b0376367c2b680c7115a02645bb8551137a03fcca88be882eb15b4a57410b818e0d34085856d039606ec0bc81750ace43cc0b6804f028105d60dd870f02ea647c243804f00461fec4308895092259b41ba89630aed05d62b681cb03765542085c56d039606ec0bc994d1689031e2b681cb037605e4ca6834d0ada06ec15f80c7168a1ee408540c7940a19a434988ad05da0904ced87f30fb215444de80f7161a04a4a8283370542031a0b8c1410a162c545b18b370e4a14620b3c16f28aa46320aed859006618820a9c00502e655d43fa885b2d7905461a78c0502da0c0204ad323265a353c04a8cac829f0d4437d8627251a5d520a5c17306a2061446097550c5618a49c040c5a82201b40978021015e5f245dc82172b221d2c944947f0292166497a8427095a12741a582a7029e0314176814b0eee23720a5c0ff057e052c05c414fa8fe5044c5489d7009248d20a4d591042e29b42c9414789e213b20a2c28b0101050657d8037168904fe6818c1f02da054a09acd9f0e1e04040098744824f05bc1084123824a4cf203cc32f066201e2079c36301e5048698380850fed017e02f8c8682373984249405b82c6016a07bc74d267a1b6407b40f98d260e7a077c0130e9103866ad802f1afd033e9aa83668197047c193905a818750440bc9859006608c40e58cc100df0494159405bb0b200cc118817900b65bd4159405b82f2616401982312822072c0928cc080a3515c3e38814802316240084049879253ac40a4043a8fe62f42188179198100d60bb8c78803700d463d4013823605ec000801309464ac407780e30d9211f41e386050e765e34092816707124c142d186a48027046c0b181c700de046c07780e30086162c06780490d921cec000817b044a1c9c30280132c2a68fc0658125267a048400e80e11446178c092856d2432016c7c8814700a203e4091818f0186086400d4123a34e484c8c7821907ba5eb207cc687116e4b9446a92f880a304942b692192cfa01440ae8cdf17464e5c1da82a3234d0386037859f023603bc07180430b16033c02486c90bc668fc092933d0362007400080f917262c6c6528c43197e1a243928663196609840b783ff10b2038444d887d04fa174a07cc06f0e42046c07780430b161b2439d800102f6089430296150bc668fc41d80e9003a03e41ab8c9d0ee2198c46b866d04de65a443981df05d616d43858be681f304940a4406f823603bc07180430b16033c364873b000205ec11287270c0a004cb0a9a3f019601bc0928163024200742b680f90292327a07cca230e4e486402d8f9101f2051c87483330b465d4c028815d272e4e8427291a70432463a067c11b0086162c07780e9347e20ec199830332d1010e08d812102f60074000856d024612d407780e30b1e1b240b38043060e1724ab684b8808703bcd1f86c90e7649bc302961501c603a40bd8049026a010c0bc8c19019e2aec7b88451170e2dfc1cd8b8c8087059c07180e901de032c39381791eba) (ReplayFast.packedGroup 6 0x6ec0018727059e51b48b9401b8376000c0e58327229d00561a6817312a5001e00180dc800b02c42fa81e4800700bc00280150a9a0494a5c8003060a5064099801b267a05c400b4003800a005409294b90a9a00bc003982f33ba5a5417680030282529c263807d00422d8c40a859f0e3a057a010c17d006e2202003c005002a0494a5c854d005e008403a802530b2005c285981100ce001c5938b01168a2d6c0248abe804b008403a8071002a001434984b304d20fd40e3801680430084a0c80048043001400a812529721534010866f0e2a00acc2196a7004a005400287150cde0494a5c93050052049400b981116d6056c10240298b1200cc0ae984103ee00a2010c005002a049499e80208057001409180148043529c0028015024a52e430c802f0a9a0084014c015000a005cc3c88ad002a005c042812530d6014200ac02f000a51fcafc807d002a0c14014867525ea29b4a0c802b0ab61614c3c985900661cd412b825d04c6187c311838702a100ae01a800500525244a0c80152bf229b497a834b0df20c14017807d28fe52e42c7933d095212bc613861900924f7c01e802b07522884027403d802a001401795f9060a00a4a4894b9006661e4a3f933d00921864536807d2e3228fa01ac0292922001400a830528fe16342c1816508921de40749863184e0f8c1f699590a7900a600a80050052160c99e8005283251fc0178005002a0c1401485832972012430c81650282616424b984d038e14f4071982f33fe0bb40bc863b0c9609b40ec817303a500a600a800500666164afc8305005e29b403e947f0e9600a42ad855d0b0a003401a86690d26674c30f834b0542193c15882bf07f20bb4ced82410fe61fd43ec885b2a0a4d745864035875a0112014c015000a61642c780f128324cf425d4015805200542c980430b29005633b80148043142c033803e802b00bc01480050aba005401e80030ab605e401a977328fe1d2cd0e80410cae02bc3bb8699004a008446e861900920eacc278a20808303b45b58598807b034c0024029802a00bc00295f900fa51fcbe492f501820d2c062941902f200a42ad886b009e03e42ad941900fa00f42cc850b00ce01dc5a28b1516b62cdc40a954b25a6131c13b832716c60104084403d8b0210c4cbb402982f20014a0c802f002a5f24a3f94b91412576430c803c802b05e400a803528fe00a4c5e80430095013e017819d16122c7459481730992100c15f871f0a91012e01780050b2615742ad88ad001a0bb4cbb819d125e2c22022d97700072c9c01b8002808700142c080430ef218ecd0e4043800a5064afc947f018216040178005008660bccee80f505da4d8c0a0812d1602012c5ad40438b020014bf7933d33cd00a600a95f928fe00bc002874b0b321654285855b0aba019c01f86931b3e4124014808702b6117a01fc141164e2c0401f89c327dd00a600280670a1657e4a3f802f018214f41fa883d02822c9c580803f27dd005600a84490b31005697a834b14a251fc36597c90cea00d401780052bf201f43a58043008a0054a5c877d009218640cd8956802b12a4365855b0b0204f4456802905da003400a83a93106495ca4797db07f21fd4024885b14424d740ce4045990e19d4002874b008a5dc40cd86f2808b5244be48675000a52e43bc99ab0d4202eccac4043895e010c3bc85930c921a840ad98832e7e01fa021c04302b222b436140438b021b2cc548169115a0104bb8803c80831a649bd83170bbd00f60248956806b57e40a480db251204bc0109799190d00be002802f33ba1a4c1cf80d3007a010c6cf804100ba0d5c0bc933d01ce31ac5ec850f023e0c9c01a8f612dea272a021c02f0246001201ec02f000a048cafc402fa94e00ba01aca6d00b6160c82c402f81ce001401781b7006a5f241828c69008204948bc4035805e039c60281c3102900be00288ad006a51fc00294a702f200bc01e855b00ce010c2cc80c330d662a468940438b0a5dc408d8c86807b00d4a3f8005294e05e4073819d005e52e40a486190926030cc3581651a26010ccbb4035800a529c0bc80e7033a085c4568035023e05b48144035b1ca2dda017ca0500370554002c02f00a6006ca53803d000a4bd41a58035008a03fc02a804f102a040c3fb818505d90156a53803d003600bc01a804509aa03fa022c4c700aa01ea01ac0050a9a00bc00d94a7007a02dc2b6805d00ad001601a802f0036529c01e80b70ada000c02b83ff00c605bc00283590089018e38d812680af03fc5918b291202241405880a7347100d6a53803d006a01bc01e8035294e00bc00d805700f500d6017801b294e02dc01a806900c501ee1bc800480d300bc3bf803c80c703fc47a8b0311f20b44058402fa94e00f405b802f0172307c1ac81b7027d01561c183d680a702dc01e94a70036021433b876706961d3c2a5802f00a601a403195390171006ea53801b01fe00f4be480550006131c00d834d00f6352202ac055003600f4a53806fb1b603fa02ac03d294e006c59699d10a95006e09a97c9294e00f405b80550036000c263837907ae065c5ef4055a94e1c3c01e8041024a01540db827880ab030c2c48186808b21549be81cc807b062c05b874b294e19dc0bc803d0e1e5f24d0e8125008a01bc9e8810d00aa0d9c37281ea80ab00f433b9a1d016e))) (q (ReplayFast.packedGroup 6 0x23e47b87f705d9022604484a303c214d41264089803e0004006801d01122bfc0258af50cc21c0c1a8875311824ccc89b8afa8113000400680890117013c04582ed07f61fdc76b84810bc6181414b8050811724bc02a408981120d4406c8b0c80db01b4c148ed6811319940bd835100621d5c01a88c10dba0bb434b87f700da3b5c0078237040e0352043c04300a217b43f481fb3472235443882ed00060b1438e828300a61bfc9da929731ce1cbc055814d0646142c2ac831d184e0ab2042c2410d1a4da2041c36500fb47cc09291f080e31324c47406d8d2e19b412387f70d7a013201dc03b1659016e021866505f500ee021870528622d2a014c8b716d1009e01a80308033029454998372f5500265a583cb2c1e35140138029003614aca9980c3003261640368008805300ec1ae960f1a8a00c401380352a6605e42c48071092e3302013c03b033a0d745308a651abe55ec01888c7118220e44389281004e3494287871f3122615494b87cb1006045c08e83230652178c1ed8c091526542c13182591a9a05e4c8f8f45005a51ec4b080d70555009e6af960f1a8a07540ce801b036200a42c48679004e58e403e8c0900b6032a03ec03b06ba55ec466927111961edc460928102f2647c2e390291c6e0d1489698eb06ee026c276823f09b21cb4150826d2246637c89a4071af8601c494381190b1248ca001c00301e501ee00180ea80ef000c2fb407580060b5a037c003311501a600193cc80c7000c49a405d80062dc202bc0031add01560018b4880a7000c595405180062d9a027c0031631012e0018b048093000c5b64047800624e2022c0030aa5010e0018b748083000c664403f80062f2a01ec0031b2d00ee0018d608073000c6ac403780062d7a01ac00306c500ce3f78111148900be00185568057000c64d402980061552005c02903da00ac01784ed039600d40058565006500d605293d5257d00ce00183670b4e08741c58553085900be0018cfa805754cc014833300562e4412c81ed0cda0b1405285390c0e02a40178647002900be18d831d00761f7414a80a8805700a41798590805354cc19982c505fe05840238b8f005204ac730827080530ccc16282ff02c203f4323866d015214e2011c0232d2a156ca5c80290b1e03c409c40298046156cc1796952b1667fc325863b297267743a6802930b261ac9ef808904dd00a600180272c7205e4c2c855506c64f7c91184ed061a0b1c11640238b12156c919401b82f2006a010d639014a041a00dc00300360dfc04184b88037000c1bf811b02ae39849528cc08033030c2969292802b1684c27400b915a023a003c1732aa5000e00181cb002a002c0018565000e45e200ac021002a000c0058563251600ac0bc8305003221ac03f4019802a1c3ca53801902f21d2c140801a8043006400a94a702f21d2c3878233050249b434f800300164c742a894f504ce006e182919e80330054a5382330006006407d8019267a000c00585628033000c040800b0e960084329801905da17842b14019802a002c00c80672a760c8ca53980d01fd006600a8003294e03fc005808100362d1466c8034802b529c01480030045002e001802f0016529c07f80150102001c00c803700662d1a01bc02f0016000ca5380ff0102001c00c8037006705e400181cb02e60c7c87980330acd00de00180810132042a005c003294e00bc07f80810082031c00181cb294e001c017808102f2006437486f5006e0104b4a80ff007e00e411995690e9600f405a85510a0a0fa40b980030e96405c1c990ef212210d42178115032a3ccc23d800b04d6202a020c179000603fc00a800703962d1c0b990f30abe054c58b403f802a49b45a3834d02e64392017c17900321ba493394a700321ba401b80030396467c00c94a7000e1ba401b802f0cee1d840b696950006027c0e5803f14be44cc1c98039011500fe001809f01ee025a017c003039600bc00181cb0066060201bc74b0bd100ce1b3999b05960b340fe4019800600dca5380190047022c0bc80ee8033000ca5381cb0046027c9368033046600e42678551007a13e401f869900321b5c0fc403fa94e008c001809f006e5a543a5870f0bd219dc094926d007200cc0e5803d09f600fc26784cd047655a4119855102f2467c131825d08760a44a6f946a807f05e400181cb00e222b45cd403daad25a54387874b0efa52e4328817507e64f7a01bc0230006027ca5380290066130c00d80ff006b0afc60080c68053529c07f8015168e02845944023a94e008c2678033005203fc00a8b73168e0d342a540338e9600ca014d4a70006008c267808b027604dc0bc8112804700d401180030aa2001c0e591608047000c01a855102f2529c00381cb025e0d9c0118d9f053e00a42b3917480531d2c2d386970562091c00181cb0cee04840e2932f0192083414d846f01225f84b6f86508047091c0018551039619dc3a587670052666c3518121038a6184c13820d04c6096414d89cb08de02444418023160100a600181cb0ace00a201ac0070006072c3a5803506ce17840174035800e000ca5740338e1e134a017c56722f100ae387874b02e900a625b87e7028a45ba012c0dd25ad0086001855102ed006e1a5926c802b1c9c001829f064e06ec00a800300360ecc0ce401b80360b3c001872710de) (q (ReplayFast.packedGroup 6 0xc49f08f0b0286029401a400b801215b400940098012003400580070e0a0014ac6933a80130034004800b000e559468f400d802201f41b2801100020064a0c8bb1001a32b2005c0071ab6002469b86db000e0014382816f02ce4a6c3158344801300240058d5b0033642c003400b800e559400880050e0a1d544609239012900260058009000d002e008855b00160ba2008c08132aa34fa003c0390092001c3bf803c800f001c02b807d06ca506401f8041009200360db834f32a1001e01c81bb0ada001a005c02300f900161ae800180020024002804f002201f402a800b001a156c011982f055a0bb409880f4801701f426485d5039d001600480012832002a000c009000201740218019000a003400e956f11aa234c438925f00520024000805d008600140068019003a009c00f804f2ade235443880810e3609d4015804909460a6415885e300aa68ac2a5998701fd007eab788d526ea007a015c0270b960024021800100ba0014006956f11ae21f404399b7009d009e004804300020174002800d2ade235400c801d00a2009c176869d3056014a013c71b0ee22354469887124be009a014c2ed004f5d5c07f80272a15007e1da882300a50076021805d006e007402893230bce2354438801e803b0174021956f11ae23543ec8871003a009e2f1801fa52e014a00ec08100861c6cafd82ed00ea09043468ecf2f6607ec1d797f30cda224c02740058012000402e80430e36001402a854b0056542c16280370b7a007c02485e700a21a44aa68ecf2bf6177402781fb06920bb2002c00900020174021804700c6178c00e8037000a03fc1628055003f1c6c2a5877100de0d2c46a88d32a8e204492f862b0c524a54928401d800607dc004800300aa0b14021801d094e02ca00ec00902f201bc71b40198012000402e80430e3615b400180190ee2235c46a87d910e2007c021868d04ea542c03a80370cda0f7c02880cd0766014a00cc0010006002402e80430e360bb400c804934722354438801d001a02fc01b950b003f178c9da8052803b002402182ed00320124d1c88d90f0e000402e801d0916013c9978086803b15c4029401980120004021805d1dae178c207805280030004008c009001701a403795528003000c000800d0a5654ca000c00900020074024800b008668e446a883911ae22143ec8873000619e400e80492a6624ac29985350bc6014c262801105da091c12a8019006e07d40fb8215015a09b200cc50b0cb61c244be81df31a62422008c08d30ba07ec32d879f006d002e0048001003a0124317800e8003002400080432832002c03d400180220024025805500120064000804880330034004895b00a50046295800faa66000a004c009001e00441a8803a80130024005801f010200640089533115a0c6431782ed098617545a24019806a0d4401840118022003e3b5800f06a209fc2a59a39033a234c3c284128023003c004801f01020d4400c941916de0b8c17686a3000624aca998333058a178c29985350022095477f961101fa18e45b04019962a2c6c3179533004d003e005800986a20024016854b161a0d44014802d12961dac13f8029005a0d44202854b1682003c1588697005a037c0b580290e36659446a8871037a053c15f80ff0ed6002437d81f700320134aec8d33270a07fc643402d86a200b4004803b163500260078061115a0024032805b160d019604e85e080c300a4007801f01020d444a580610cda0ac487c40618ed609fa014c02d00522dca016c00f003e020c040400f803e02041768061005a003ccee9695102a2c5c32e8084801f018400794b900ca4cf40368002805b007c0408061001e01941a88031006a01ac016800c80db542ca7080a50e9a493c1608073058a1b94072406b83ee542c05294b90ce601f43a6802333ba0ab44a3931b0da500b6032806106a200c401a80a5001e52e4176933d06a200c499f802d054a2d14264814a801f01841768241003e02041a8855d0ab6003403686fb001e06ac58a80711689003e030801f0102156c006835105da09042ae806d0e3e01f43bb80650e9a003c03585e30c1e060c07f80a5063253840fb80791526041c4e3406d962e01c45a3406b80ca0d44a85802680cb0bb4120835100da1c14032800d0cce06ac5a3891316822d14992806b118e65b45a14065803e0204030807d0e9a008c2ad82ad0006051c032406d803e020403082ed283201b2042c201168d01b65918b09177e0672030c2ed04820d440308b2d0cce0022030c2ed06a20214460957b00530d442a58b46803f15b402281768027072c06e916480170004001817b014a002ca9982c50666018426540018002003400e801f011200a4025803700da03fc01a802b057e1c2c045941900861c8c0098589326a496402940138b3a007402580130e92178cc33805281170074045804a8053022400f8001001a00741a8802915fe01b407f870729422d02036c0a5012e024a014c3510122007c00e9667011200040069325119221f403680ff014a025c04987450e862bd461285830bc61814047933d0051025e009873f067214cc612820f0d9101b61a89325119221cc00f801d2cce05ecc07806d05d9024e00f801d24de1d143a18589184a185c1178a0081231a542519419011209343fb983d02c6055c1b380a30635) (ReplayFast.packedGroup 4 0x40bc8003000e001400481cb0021002600d8016800b1d341b38e231d6600140374007800e00240e580451815002600b81251dfd001e00385e1001a072c0178c0a800f22b401180168007003400181cb020a0022001c019000e072c0058a07000605e41628333002a004a005c025000f001c0058583001d001e00c800300160b1419995330af605e4003801d09260bccbaf89b10442321a00ec367257e5d7c4e040198a12000a00ac0fd2a65004e03b919e8023000402c805f0001001e2ad8067000d003600d800b82f2005a004c1790029001e009800d0e9a0044003800900161d340068011000e00240108002801716140058d31003d002e00182c515260bf412c801c801300040bc8009000602942c080fd139600cc12e801c80131664004800b003207ca00bc0ef000100567828025055a005403f800302b602940a386e4802b0bbc2a28025002a005c0134015802a000c0a38384802b000c00a8545004f272c0004015870a009400b80a50029008e00d8566800f048c003401f81a2001a00ed83d000d00663018006802767740034011a67a001a006c693000d002e2568006801312d4003c00b0012043c003400b800a001a004c19d000e002438280050eaa233493888cb0f0e06ec2b685730a16144c40a800b06ee0dd415083230396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39083 : (runProg 6 (evenMask 217) (s39083,get4 s39083 0) p39083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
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
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s39083 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R Z7028 u47 47),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R Z4570 u106 106),Z7806,(R Z938 u27 27)⟩,⟨(R u53 Z1881 53),(R Z5390 u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2693,Z6186,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z181 1),Z3794,Z7161,(R u1 Z181 1)⟩,⟨(R Z1153 u31 31),Z4674,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2030,Z5701,Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z6426,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4009 u78 78) u106 106),(R Z7339 u46 46),(R u1 Z404 1)⟩,⟨Z1339,(R Z4845 u78 78),Z1339,Z1339⟩,⟨(R Z2236 u123 123),(R Z5777 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2950 57),(R Z6702 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z653,Z4286,(R (R Z7530 u64 64) u128 128),Z653⟩,⟨(R u65 Z1689 65),(R Z5248 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z5860,Z2485,Z2485⟩,⟨Z3317,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z7063,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4597,(R Z7833 u46 46),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z5408,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2717,Z6256,Z2717,Z2717⟩⟩,⟨⟨(R Z249 u22 22),Z3832,(R (R Z7187 u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1182,Z4696,Z1182,Z1182⟩,⟨Z2061,Z5721,Z2061,Z2061⟩,⟨(R u117 Z2847 117),Z6494,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,(R Z4027 u78 78),(R Z7373 u46 46),Z461⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z4861 u78 78) u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2265,(R Z5793 u109 109),Z2265,Z2265⟩,⟨(R u57 Z3010 57),Z6740,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4474 u106 106),Z7661,(R u15 Z707 15)⟩,⟨Z1736,(R Z5275 u106 106),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5966,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,(R Z6913 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3716,Z7082,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z4624 u109 109),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1972,Z5661,Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z6310,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3873,(R (R Z7247 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z4732,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2082,Z5744,Z2082,Z2082⟩,⟨(R Z2906 u128 128),Z6564,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4047 u78 78),(R Z7430 u46 46),(R u4 Z548 4)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z4877 u78 78) u109 109),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,⟨(R Z2294 u106 106),(R Z5820 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z6776 u47 47),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u32 Z774 32),Z4502,(R (R Z7717 u64 64) u128 128),(R u32 Z774 32)⟩,⟨Z1808,Z5301,Z1808,Z1808⟩,⟨Z2607,Z6034,Z2607,Z2607⟩,⟨Z3465,Z6935,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R Z7133 u46 46),(R u68 Z162 68)⟩,⟨(R u86 Z1118 86),(R Z4645 u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2005,Z5678,Z2005,Z2005⟩,⟨(R u53 Z2758 53),Z6362,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3926,Z7295,(R u68 Z361 68)⟩,⟨Z1313,(R (R Z4789 u78 78) u106 106),Z1313,Z1313⟩,⟨(R Z2161 u46 46),(R (R Z5761 u106 106) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6650 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z587 68),Z4238,(R (R Z7457 u31 31) u46 46),(R u68 Z587 68)⟩,⟨(R u86 Z1544 86),(R Z4893 u78 78),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2448 u109 109),(R Z5837 u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3205 u128 128),(R Z6835 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z873,Z4546,(R (R Z7768 u64 64) u128 128),Z873⟩,⟨(R u4 Z1838 4),Z5360,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2665 u123 123),Z6118,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3564,(R Z6989 u47 47),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u91 Z945 91),(R Z4577 u106 106),(R (R Z7812 u46 46) u47 47),(R u91 Z945 91)⟩,⟨(R u117 Z1900 117),(R Z5396 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,(R Z6218 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R Z7168 u46 46),(R u65 Z206 65)⟩,⟨Z1161,Z4679,Z1161,Z1161⟩,⟨Z2036,Z5706,Z2036,Z2036⟩,⟨(R u53 Z2819 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4013 u78 78),Z7343,(R u65 Z422 65)⟩,⟨(R u91 Z1370 91),(R (R Z4849 u78 78) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u123 123),(R Z5781 u106 106),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2954 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z658,Z4300,(R (R Z7587 u64 64) u128 128),Z658⟩,⟨(R u65 Z1700 65),Z5259,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z5864,Z2493,Z2493⟩,⟨Z3339,Z6886,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R (R Z7067 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4604,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1955,Z5413,Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z6274,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z254 u22 22),Z3839,Z7194,(R Z254 u22 22)⟩,⟨(R u32 Z1202 32),Z4706,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2067,(R Z5726 u109 109),Z2067,Z2067⟩,⟨Z2865,(R Z6518 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R Z487 u78 78),(R Z4032 u78 78),(R (R Z7387 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u32 Z1412 32),(R (R Z4865 u78 78) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2273,Z5804,Z2273,Z2273⟩,⟨Z3060,(R Z6745 u47 47),Z3060,Z3060⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z4481 u109 109),(R (R Z7672 u64 64) u128 128),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R Z1762 u106 106),Z5284,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z5986,Z2560,Z2560⟩,⟨Z3417,Z6920,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,Z7093,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4629 u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1976,(R Z5665 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z6326,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3877,(R (R Z7262 u31 31) u47 47),(R Z333 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z4774 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z5748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u128 128),(R (R Z6590 u31 31) u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4210,Z7436,(R u4 Z557 4)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z4881 u78 78) u109 109),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5825 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6784 u31 31),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4512,(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1816,Z5307,Z1816,Z1816⟩,⟨Z2611,Z6054,Z2611,Z2611⟩,⟨Z3491,Z6940,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3762,(R (R Z7141 u31 31) u46 46),(R u68 Z166 68)⟩,⟨(R u86 Z1123 86),Z4649,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2011,(R Z5683 u109 109),Z2011,Z2011⟩,⟨(R u117 Z2781 117),Z6378,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3967,Z7299,(R u68 Z371 68)⟩,⟨Z1319,(R Z4793 u78 78),Z1319,Z1319⟩,⟨(R Z2214 u47 47),(R (R Z5765 u106 106) u109 109),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2934 121),(R Z6662 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4248,(R (R Z7467 u64 64) u128 128),Z595⟩,⟨(R u32 Z1617 32),(R Z4897 u78 78),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2452 u79 79),Z5843,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3209,(R Z6845 u47 47),Z3209,Z3209⟩⟩,⟨⟨(R Z890 u22 22),Z4552,(R (R Z7783 u31 31) u46 46),(R Z890 u22 22)⟩,⟨(R u68 Z1854 68),(R Z5365 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z6142,Z2669,Z2669⟩,⟨Z3570,(R Z7001 u31 31),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7042,(R u65 Z20 65)⟩,⟨(R u91 Z961 91),(R Z4583 u106 106),(R (R Z7817 u64 64) u128 128),(R u91 Z961 91)⟩,⟨(R u117 Z1913 117),Z5400,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2706,(R (R Z6232 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3809,Z7173,(R u65 Z213 65)⟩,⟨Z1169,Z4685,Z1169,Z1169⟩,⟨Z2044,(R Z5710 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2833 117),Z6466,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4018 u78 78) u109 109),(R Z7358 u46 46),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R Z4853 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2248,(R Z5785 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2974 121),Z6723,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z666,Z4308,(R Z7620 u47 47),Z666⟩,⟨Z1718,Z5265,Z1718,Z1718⟩,⟨Z2502,Z5868,Z2502,Z2502⟩,⟨Z3353,(R Z6898 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3694,(R Z7073 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4610,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1963,Z5417,Z1963,Z1963⟩,⟨(R u53 Z2729 53),(R Z6284 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,Z3858,(R Z7199 u47 47),Z281⟩,⟨(R u86 Z1212 86),Z4714,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2072,(R Z5730 u109 109),Z2072,Z2072⟩,⟨(R Z2881 u64 64),(R (R Z6532 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4038 u78 78),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1423 91),(R Z4869 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2278,Z5810,Z2278,Z2278⟩,⟨(R Z3074 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z758,Z4488,(R Z7683 u46 46),Z758⟩,⟨Z1771,(R Z5288 u109 109),Z1771,Z1771⟩,⟨Z2580,Z6006,Z2580,Z2580⟩,⟨Z3430,Z6924,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,(R (R Z7106 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1104 86),(R Z4636 u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1984,(R Z5669 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2749 117),(R Z6338 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R Z7280 u47 47),(R u4 Z340 4)⟩,⟨Z1290,(R Z4778 u78 78),Z1290,Z1290⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5753 u106 106) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2917 57),Z6610,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4215 u106 106),(R Z7444 u31 31),(R u4 Z564 4)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z4885 u78 78),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5829 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z6789 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4526,(R (R Z7747 u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1825 4),Z5312,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R Z6086 u46 46),Z2634,Z2634⟩,⟨Z3505,Z6949,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,Z7147,(R u68 Z170 68)⟩,⟨(R u86 Z1127 86),Z4656,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2021,Z5687,Z2021,Z2021⟩,⟨(R u117 Z2785 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3986 u78 78),(R Z7303 u46 46),(R u68 Z378 68)⟩,⟨Z1330,(R Z4797 u78 78),Z1330,Z1330⟩,⟨Z2219,(R Z5769 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2942 121),(R Z6674 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u29 Z609 29),Z4270,(R (R Z7478 u64 64) u128 128),(R u29 Z609 29)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z4901 u78 78),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5849,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z6859 u46 46),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z899,(R (R Z4558 u106 106) u109 109),(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),Z899⟩,⟨(R u68 Z1862 68),(R (R Z5374 u106 106) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2674,(R Z6158 u47 47),Z2674,Z2674⟩,⟨Z3593,(R (R (R Z7008 u31 31) u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7057,(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4588 u106 106),(R Z7824 u47 47),(R u4 Z976 4)⟩,⟨Z1931,Z5404,Z1931,Z1931⟩,⟨Z2713,Z6242,Z2713,Z2713⟩⟩,⟨⟨Z225,Z3828,Z7180,Z225⟩,⟨Z1177,Z4690,Z1177,Z1177⟩,⟨Z2055,(R Z5716 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2843 117),Z6486,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z446,(R Z4022 u78 78),(R Z7364 u31 31),Z446⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z4857 u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2258,(R Z5789 u109 109),Z2258,Z2258⟩,⟨(R u121 Z2981 121),Z6733,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4312,(R (R Z7642 u64 64) u128 128),(R Z676 u46 46)⟩,⟨Z1726,(R Z5270 u106 106),Z1726,Z1726⟩,⟨(R Z2506 u128 128),Z5872,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3373,Z6906,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R Z7078 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4616,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1967,Z5657,Z1967,Z1967⟩,⟨(R (R u53 Z2736 53) u61 61),Z6294,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z310,Z3862,(R Z7234 u46 46),Z310⟩,⟨(R u86 Z1224 86),Z4726,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2078,Z5737,Z2078,Z2078⟩,⟨Z2895,Z6550,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z529 91),(R Z4043 u78 78),(R Z7407 u46 46),(R u91 Z529 91)⟩,⟨Z1435,(R Z4873 u78 78),Z1435,Z1435⟩,⟨(R Z2290 u106 106),Z5814,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3092,(R Z6770 u31 31),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z762 15),Z4496,(R (R Z7696 u64 64) u128 128),(R u15 Z762 15)⟩,⟨Z1788,Z5292,Z1788,Z1788⟩,⟨Z2585,Z6022,Z2585,Z2585⟩,⟨Z3458,Z6930,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,Z7123,(R u4 Z158 4)⟩,⟨(R u86 Z1113 86),(R Z4641 u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2001 u47 47),Z5673,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2753,(R (R Z6348 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3885,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1302,(R Z4782 u78 78),Z1302,Z1302⟩,⟨Z2151,(R Z5757 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2922 57),Z6630,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4222 u109 109),Z7451,(R u68 Z580 68)⟩,⟨(R u32 Z1512 32),(R Z4889 u78 78),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2432,(R Z5833 u109 109),Z2432,Z2432⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6805 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z840 65),Z4532,(R Z7759 u46 46),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5355 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R (R Z6100 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3540,(R (R Z6970 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3786,(R Z7154 u46 46),(R u68 Z174 68)⟩,⟨Z1132,Z4668,Z1132,Z1132⟩,⟨Z2026,Z5695,Z2026,Z2026⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6412,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4003 u78 78),Z7310,(R u1 Z389 1)⟩,⟨Z1335,(R Z4840 u78 78),Z1335,Z1335⟩,⟨Z2226,(R Z5773 u106 106),Z2226,Z2226⟩,⟨Z2946,(R (R Z6688 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4278,(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5201,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5855,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6870 u46 46),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z914,(R Z4565 u106 106),(R Z7800 u47 47),Z914⟩,⟨Z1871,(R Z5379 u106 106),Z1871,Z1871⟩,⟨Z2680,Z6170,Z2680,Z2680⟩,⟨Z3613,(R Z7018 u46 46),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R (R Z7030 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z940,(R Z4572 u106 106),(R (R Z7807 u64 64) u128 128),Z940⟩,⟨(R u53 Z1885 53),(R Z5392 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2694,Z6206,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z188 1),Z3799,(R (R Z7162 u64 64) u128 128),(R u1 Z188 1)⟩,⟨(R Z1155 u31 31),Z4676,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2032,Z5702,Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z6430,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4010 u78 78) u106 106),(R Z7340 u47 47),(R u65 Z415 65)⟩,⟨Z1340,(R Z4846 u78 78),Z1340,Z1340⟩,⟨(R Z2238 u123 123),(R Z5778 u106 106),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2951 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,Z4290,(R (R Z7545 u64 64) u128 128),Z654⟩,⟨(R u65 Z1692 65),Z5249,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z5861,Z2487,Z2487⟩,⟨Z3319,(R (R Z6883 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7064 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z4598,(R Z7834 u47 47),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),Z5409,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2718,(R Z6260 u31 31),Z2718,Z2718⟩⟩,⟨⟨Z250,Z3833,Z7190,Z250⟩,⟨(R u32 Z1187 32),Z4702,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2064,Z5723,Z2064,Z2064⟩,⟨(R u117 Z2848 117),Z6506,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z462,(R Z4028 u78 78),(R (R Z7376 u64 64) u128 128),Z462⟩,⟨Z1394,(R (R Z4862 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2266,(R Z5794 u109 109),Z2266,Z2266⟩,⟨(R u57 Z3011 57),Z6742,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4475 u106 106),(R Z7663 u46 46),(R u15 Z710 15)⟩,⟨Z1744,(R Z5276 u106 106),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5970,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z6914 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,Z7087,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z4625 u109 109),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1973,Z5662,Z1973,Z1973⟩,⟨(R u117 Z2741 117),(R Z6314 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3874,(R Z7254 u47 47),(R Z329 u79 79)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z4768 u78 78),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨(R Z2907 u128 128),(R (R Z6566 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4048 u78 78),(R Z7431 u47 47),(R u4 Z551 4)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z4878 u78 78) u109 109),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5821 u109 109),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R (R Z3100 u123 123) u128 128),Z6777,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u32 Z777 32),Z4505,(R (R Z7722 u64 64) u128 128),(R u32 Z777 32)⟩,⟨Z1813,Z5302,Z1813,Z1813⟩,⟨Z2608,Z6038,Z2608,Z2608⟩,⟨Z3467,Z6936,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R Z7134 u47 47),(R u68 Z163 68)⟩,⟨(R u86 Z1119 86),(R Z4646 u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2007,Z5679,Z2007,Z2007⟩,⟨(R u53 Z2759 53),(R Z6366 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3934 u106 106),Z7296,(R u68 Z365 68)⟩,⟨Z1314,(R Z4790 u78 78),Z1314,Z1314⟩,⟨Z2189,(R (R Z5762 u106 106) u109 109),Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4242,(R (R Z7458 u31 31) u47 47),(R u68 Z589 68)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z4894 u78 78),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5838,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z879,Z4548,(R (R Z7773 u31 31) u47 47),Z879⟩,⟨(R u68 Z1848 68),Z5361,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6122,Z2666,Z2666⟩,⟨Z3566,(R (R Z6991 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R (R Z7036 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z950,(R Z4578 u106 106),(R Z7813 u46 46),Z950⟩,⟨(R u117 Z1903 117),Z5397,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,(R Z6222 u47 47),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z207 65),Z3805,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1163,Z4680,Z1163,Z1163⟩,⟨Z2038,Z5707,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6450,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4014 u78 78),(R Z7349 u46 46),(R u65 Z424 65)⟩,⟨(R u91 Z1372 91),(R Z4850 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,(R Z5782 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,Z4302,(R (R Z7596 u64 64) u128 128),Z660⟩,⟨(R u65 Z1703 65),(R Z5260 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,Z5865,Z2495,Z2495⟩,⟨Z3341,Z6891,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,Z7068,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4606,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1957,Z5414,Z1957,Z1957⟩,⟨(R u53 Z2725 53),(R Z6278 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3840,Z7196,(R u86 Z264 86)⟩,⟨(R Z1205 u22 22),Z4707,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2068,(R Z5727 u109 109),Z2068,Z2068⟩,⟨Z2871,Z6526,Z2871,Z2871⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4033 u78 78),(R Z7388 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1413 32),(R (R Z4866 u78 78) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2274,Z5805,Z2274,Z2274⟩,⟨Z3062,Z6746,Z3062,Z3062⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z4482 u109 109),(R Z7675 u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1763 u106 106),(R Z5285 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2573,Z5990,Z2573,Z2573⟩,⟨Z3418,Z6921,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R (R Z7094 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4630 u109 109),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1977,(R Z5666 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z6330,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3878,(R (R (R Z7264 u31 31) u64 64) u128 128),Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4775 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2102 57),Z5749,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2911 u128 128),(R Z6594 u31 31),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4211,(R Z7440 u46 46),(R u4 Z560 4)⟩,⟨Z1500,(R (R Z4882 u78 78) u109 109),Z1500,Z1500⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5826 u109 109),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6785,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4514 u106 106),(R (R Z7732 u64 64) u128 128),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1817,Z5308,Z1817,Z1817⟩,⟨Z2613,Z6074,Z2613,Z2613⟩,⟨Z3495,(R Z6942 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,(R (R Z7142 u31 31) u47 47),(R u68 Z167 68)⟩,⟨(R u86 Z1124 86),Z4650,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2012,(R Z5684 u109 109),Z2012,Z2012⟩,⟨(R u117 Z2782 117),Z6382,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3982 u78 78),Z7300,(R u68 Z372 68)⟩,⟨Z1325,(R Z4794 u78 78),Z1325,Z1325⟩,⟨(R Z2215 u47 47),(R (R Z5766 u106 106) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2939 121),Z6666,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,Z4250,Z7468,Z599⟩,⟨(R u32 Z1618 32),(R Z4898 u78 78),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z5846,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3211,(R (R Z6847 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z891 86),(R Z4553 u106 106),(R (R Z7784 u31 31) u47 47),(R u86 Z891 86)⟩,⟨(R u68 Z1857 68),Z5366,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,Z6146,Z2670,Z2670⟩,⟨Z3585,(R Z7004 u31 31),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7048,(R u65 Z21 65)⟩,⟨Z966,(R Z4585 u106 106),(R Z7820 u47 47),Z966⟩,⟨(R Z1919 u109 109),Z5401,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2707,Z6234,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3823,Z7176,(R u65 Z214 65)⟩,⟨Z1172,Z4686,Z1172,Z1172⟩,⟨Z2046,(R Z5713 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2834 117),Z6470,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4019 u78 78) u109 109),Z7360,(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),(R Z4854 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2254,(R Z5786 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2976 121),Z6725,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z669,Z4309,(R (R (R Z7631 u47 47) u64 64) u128 128),Z669⟩,⟨Z1720,Z5267,Z1720,Z1720⟩,⟨(R Z2503 u128 128),Z5869,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3355,Z6899,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,Z7074,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4612,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1964,(R Z5653 u106 106),Z1964,Z1964⟩,⟨(R u53 Z2731 53),Z6286,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3859,(R (R Z7201 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1215,Z4718,Z1215,Z1215⟩,⟨Z2073,(R Z5731 u109 109),Z2073,Z2073⟩,⟨(R Z2883 u64 64),(R Z6536 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,(R Z4040 u78 78),(R (R (R Z7396 u47 47) u64 64) u128 128),Z493⟩,⟨(R u91 Z1424 91),(R Z4870 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2285,Z5811,Z2285,Z2285⟩,⟨(R Z3075 u64 64),Z6764,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z759 15),Z4489,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u15 Z759 15)⟩,⟨Z1777,(R Z5289 u109 109),Z1777,Z1777⟩,⟨Z2581,Z6010,Z2581,Z2581⟩,⟨Z3451,Z6925,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,(R Z7114 u46 46),(R u4 Z153 4)⟩,⟨(R u86 Z1105 86),(R Z4637 u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1990,(R Z5670 u106 106),Z1990,Z1990⟩,⟨(R u117 Z2750 117),(R Z6340 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R (R Z7282 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1296,(R Z4779 u78 78),Z1296,Z1296⟩,⟨Z2138,(R Z5754 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2918 57),Z6622,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4218,Z7447,(R u4 Z566 4)⟩,⟨(R u29 Z1506 29),(R Z4886 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5830 u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6790 u47 47),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4528,(R (R Z7753 u64 64) u128 128),Z811⟩,⟨(R u4 Z1827 4),Z5352,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,(R Z6090 u47 47),Z2635,Z2635⟩,⟨Z3536,Z6964,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,(R Z7148 u46 46),(R u68 Z171 68)⟩,⟨(R u86 Z1128 86),Z4660,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2023,Z5691,Z2023,Z2023⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6400 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3988 u78 78),(R Z7304 u47 47),(R u68 Z379 68)⟩,⟨Z1331,(R Z4798 u78 78),Z1331,Z1331⟩,⟨Z2220,(R Z5770 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2943 121),(R Z6678 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R Z4273 u106 106),(R (R Z7482 u64 64) u128 128),(R u29 (R u15 Z615 15) 29)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z4902 u78 78),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5850,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z6862 u64 64) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4560 u106 106) u109 109),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u86 Z901 86)⟩,⟨(R u68 Z1863 68),(R Z5375 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2675,Z6162,Z2675,Z2675⟩,⟨Z3594,Z7009,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7058,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z4590 u109 109),(R (R Z7826 u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z1937,Z5405,Z1937,Z1937⟩,⟨Z2714,Z6246,Z2714,Z2714⟩⟩,⟨⟨Z228,Z3829,Z7182,Z228⟩,⟨Z1178,Z4691,Z1178,Z1178⟩,⟨Z2056,Z5718,Z2056,Z2056⟩,⟨(R u117 Z2844 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z452,(R Z4024 u78 78),(R (R Z7366 u31 31) u46 46),Z452⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z4858 u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2259,(R Z5790 u109 109),Z2259,Z2259⟩,⟨(R u57 Z3000 57),Z6734,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4470,(R (R Z7651 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1729,(R Z5271 u106 106),Z1729,Z1729⟩,⟨Z2507,Z5954,Z2507,Z2507⟩,⟨Z3375,(R Z6908 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,(R Z7079 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z4619,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u117 Z2737 117),Z6298,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z311,Z3863,(R Z7235 u47 47),Z311⟩,⟨(R Z1233 u96 96),Z4729,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2079,Z5740,Z2079,Z2079⟩,⟨Z2897,(R Z6554 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u91 Z535 91),(R Z4044 u78 78),(R (R Z7410 u64 64) u128 128),(R u91 Z535 91)⟩,⟨Z1436,(R Z4874 u78 78),Z1436,Z1436⟩,⟨(R Z2291 u106 106),Z5816,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3093,Z6773,Z3093,Z3093⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4497,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1789,Z5294,Z1789,Z1789⟩,⟨Z2600,(R (R Z6026 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3460,(R (R Z6931 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,(R (R Z7127 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u86 Z1114 86),(R Z4642 u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2002 u47 47),Z5675,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2754 53),Z6350,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R (R Z7292 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1305,(R Z4783 u78 78),Z1305,Z1305⟩,⟨(R Z2157 u46 46),(R Z5758 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2926 57),Z6634,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4223 u109 109),(R (R Z7452 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u32 Z1513 32),(R Z4890 u78 78),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2433,(R Z5834 u109 109),Z2433,Z2433⟩,⟨Z3201,(R Z6814 u46 46),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z845 65),Z4538,(R (R Z7762 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z5356,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6106,Z2658,Z2658⟩,⟨Z3543,(R Z6978 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z175,Z3787,(R Z7155 u47 47),Z175⟩,⟨Z1135,Z4670,Z1135,Z1135⟩,⟨Z2027,Z5697,Z2027,Z2027⟩,⟨Z2806,(R Z6414 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),(R Z4004 u78 78),(R Z7316 u46 46),(R u1 Z392 1)⟩,⟨Z1336,(R (R Z4841 u78 78) u109 109),Z1336,Z1336⟩,⟨Z2228,(R Z5774 u106 106),Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R Z4281 u109 109),(R (R Z7488 u64 64) u128 128),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1663 1),Z5205,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z5856,Z2481,Z2481⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z917,(R Z4566 u106 106),Z7801,Z917⟩,⟨(R u53 Z1874 53),(R Z5380 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,Z6174,Z2681,Z2681⟩,⟨Z3614,(R Z7019 u47 47),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z941 u27 27),(R Z4573 u106 106),(R Z7809 u47 47),(R Z941 u27 27)⟩,⟨(R u53 Z1888 53),(R Z5393 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2697,Z6210,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z193 1),Z3800,(R (R Z7166 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1158,Z4677,Z1158,Z1158⟩,⟨Z2033,Z5704,Z2033,Z2033⟩,⟨(R u53 Z2817 53),Z6442,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4011 u78 78) u106 106),Z7341,(R u65 Z418 65)⟩,⟨(R u91 Z1368 91),(R Z4847 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2239 u123 123),(R Z5779 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2952 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z655,Z4294,(R (R Z7566 u64 64) u128 128),Z655⟩,⟨(R u65 Z1694 65),Z5255,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z5862,Z2489,Z2489⟩,⟨Z3331,Z6884,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7065 u47 47),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z4600,(R (R Z7836 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1952,Z5411,Z1952,Z1952⟩,⟨(R u53 Z2721 53),Z6266,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z251 u22 22),Z3835,Z7191,(R Z251 u22 22)⟩,⟨(R u32 Z1191 32),Z4704,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2065,Z5724,Z2065,Z2065⟩,⟨Z2857,Z6510,Z2857,Z2857⟩⟩,⟨⟨Z464,(R Z4029 u78 78),(R Z7379 u46 46),Z464⟩,⟨(R u32 Z1405 32),(R (R Z4863 u78 78) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2267,(R Z5795 u109 109),Z2267,Z2267⟩,⟨(R u57 Z3013 57),Z6743,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4477,(R (R Z7666 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R Z1760 u106 106),(R Z5277 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5974,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R (R Z6916 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3721,Z7088,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z4626 u109 109),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1974,(R Z5663 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2742 117),Z6318,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3875,(R (R Z7256 u64 64) u128 128),Z330⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4772 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2086 57),Z5746,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,(R (R Z6568 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z554 4),Z4190,(R (R Z7433 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z4879 u78 78) u109 109),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5822 u109 109),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z6778 u64 64) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u32 Z778 32),Z4506,(R (R Z7726 u64 64) u128 128),(R u32 Z778 32)⟩,⟨Z1814,Z5305,Z1814,Z1814⟩,⟨Z2609,Z6042,Z2609,Z2609⟩,⟨Z3488,(R Z6937 u31 31),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3760,Z7135,(R u68 Z164 68)⟩,⟨(R u86 Z1120 86),(R Z4647 u109 109),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2008,(R Z5681 u109 109),Z2008,Z2008⟩,⟨(R u53 Z2761 53),Z6370,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3939,Z7297,(R u68 Z366 68)⟩,⟨Z1315,(R (R Z4791 u78 78) u109 109),Z1315,Z1315⟩,⟨Z2198,(R (R Z5763 u106 106) u109 109),Z2198,Z2198⟩,⟨(R u121 Z2932 121),Z6654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4245,(R (R (R Z7460 u31 31) u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u91 Z1597 91),(R Z4895 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2450 u79 79) u109 109),Z5839,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3207 u128 128),(R Z6839 u31 31),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z885 u22 22),Z4550,(R (R (R Z7775 u31 31) u64 64) u128 128),(R Z885 u22 22)⟩,⟨(R u68 Z1851 68),Z5362,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6126,Z2667,Z2667⟩,⟨Z3568,(R Z6998 u47 47),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,Z7037,(R u1 Z17 1)⟩,⟨(R u91 Z954 91),(R Z4581 u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u91 Z954 91)⟩,⟨(R u117 Z1907 117),Z5398,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2703,Z6226,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z208 65),Z3806,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1164,Z4681,Z1164,Z1164⟩,⟨Z2039,(R Z5708 u106 106),Z2039,Z2039⟩,⟨(R u53 Z2821 53),Z6454,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4016 u78 78),(R (R Z7352 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u91 Z1373 91),(R (R Z4851 u78 78) u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2243,(R Z5783 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2956 57),Z6715,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z663,Z4305,(R (R Z7611 u64 64) u128 128),Z663⟩,⟨Z1706,Z5262,Z1706,Z1706⟩,⟨Z2498,Z5866,Z2498,Z2498⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7071,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z4608,(R Z7844 u46 46),(R u68 Z1002 68)⟩,⟨Z1959,Z5415,Z1959,Z1959⟩,⟨(R u53 Z2726 53),(R Z6280 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u86 Z270 86),Z3841,Z7197,(R u86 Z270 86)⟩,⟨(R u86 Z1209 86),Z4708,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2070,(R Z5728 u109 109),Z2070,Z2070⟩,⟨Z2878,(R (R Z6529 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z490 u106 106),(R Z4034 u78 78),(R (R Z7391 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R Z1418 u27 27),(R (R Z4867 u78 78) u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2275,Z5806,Z2275,Z2275⟩,⟨Z3072,(R (R Z6747 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z4483 u109 109),(R (R Z7677 u64 64) u128 128),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1764 u106 106),(R Z5286 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,(R Z5994 u31 31),Z2576,Z2576⟩,⟨Z3422,Z6922,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,Z7096,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4632 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1978,(R Z5667 u106 106),Z1978,Z1978⟩,⟨(R u117 Z2747 117),(R Z6334 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R (R Z7271 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4776 u78 78) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2123 121),Z5750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4213 u106 106),(R Z7441 u47 47),(R u4 Z561 4)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z4883 u78 78),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨Z2388,(R Z5827 u109 109),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6787,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4520,(R (R (R Z7740 u31 31) u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨Z2622,Z6078,Z2622,Z2622⟩,⟨Z3498,(R Z6943 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3775,(R (R (R Z7144 u31 31) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u86 Z1125 86),Z4651,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2013,(R Z5685 u109 109),Z2013,Z2013⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6386 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3984 u78 78),Z7301,(R u68 Z373 68)⟩,⟨Z1326,(R Z4795 u78 78),Z1326,Z1326⟩,⟨Z2216,(R (R Z5767 u106 106) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u29 (R u15 Z602 15) 29),Z4252,(R Z7475 u46 46),(R u29 (R u15 Z602 15) 29)⟩,⟨(R u32 Z1620 32),(R Z4899 u78 78),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2454,Z5847,Z2454,Z2454⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6852 u31 31) u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4554 u106 106),(R (R Z7788 u31 31) u47 47),(R u86 Z895 86)⟩,⟨(R u68 Z1859 68),Z5372,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z6150,Z2671,Z2671⟩,⟨Z3589,(R (R Z7005 u31 31) u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7052 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z970,(R Z4586 u106 106),Z7821,Z970⟩,⟨Z1924,Z5402,Z1924,Z1924⟩,⟨Z2709,Z6236,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z218 65),Z3826,Z7177,(R u65 Z218 65)⟩,⟨Z1173,Z4688,Z1173,Z1173⟩,⟨Z2052,(R Z5714 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2835 117),Z6474,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z436,(R (R Z4020 u78 78) u109 109),(R (R Z7361 u64 64) u128 128),Z436⟩,⟨(R u91 Z1381 91),(R Z4855 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2255,(R Z5787 u106 106),Z2255,Z2255⟩,⟨(R u121 Z2977 121),(R Z6727 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4310,(R (R Z7632 u64 64) u128 128),(R Z674 u46 46)⟩,⟨Z1723,(R Z5268 u106 106),Z1723,Z1723⟩,⟨(R Z2504 u128 128),Z5870,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3357,(R (R Z6900 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,Z7076,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z4613,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1965,Z5654,Z1965,Z1965⟩,⟨(R u53 Z2732 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z297,Z3860,Z7220,Z297⟩,⟨Z1218,Z4721,Z1218,Z1218⟩,⟨Z2076,Z5732,Z2076,Z2076⟩,⟨Z2891,Z6544,Z2891,Z2891⟩⟩,⟨⟨(R Z517 u27 27),(R Z4041 u78 78),(R (R Z7397 u64 64) u128 128),(R Z517 u27 27)⟩,⟨(R u91 Z1429 91),(R Z4871 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2287,Z5812,Z2287,Z2287⟩,⟨(R Z3077 u64 64),Z6767,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z760 15),Z4490,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u15 Z760 15)⟩,⟨Z1782,(R Z5290 u109 109),Z1782,Z1782⟩,⟨Z2582,(R Z6014 u46 46),Z2582,Z2582⟩,⟨Z3454,Z6926,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R (R Z7117 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1107 86),(R Z4638 u109 109),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1998 u47 47),(R Z5671 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2751 117),Z6342,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,(R (R Z7287 u46 46) u47 47),(R u4 Z345 4)⟩,⟨Z1299,(R Z4780 u78 78),Z1299,Z1299⟩,⟨Z2140,(R Z5755 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2920 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4220,(R Z7449 u46 46),(R u68 Z574 68)⟩,⟨(R u29 Z1507 29),(R Z4887 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5831 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6791,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4529,(R Z7755 u46 46),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z5353 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2637,Z6094,Z2637,Z2637⟩,⟨Z3538,(R Z6967 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3782,Z7150,(R u68 Z172 68)⟩,⟨Z1129,Z4662,Z1129,Z1129⟩,⟨Z2024,Z5692,Z2024,Z2024⟩,⟨(R u117 Z2787 117),Z6402,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,(R Z4001 u78 78),Z7305,Z384⟩,⟨Z1332,(R Z4838 u78 78),Z1332,Z1332⟩,⟨Z2222,(R Z5771 u106 106),Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4274 u106 106),(R (R Z7483 u46 46) u47 47),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z4903 u78 78),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5852,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R Z6865 u46 46),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4562 u106 106),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u86 Z903 86)⟩,⟨(R u68 Z1864 68),(R Z5376 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,(R (R Z6166 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3595,(R Z7013 u47 47),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R Z7059 u31 31),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4594,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1940,Z5406,Z1940,Z1940⟩,⟨Z2715,Z6250,Z2715,Z2715⟩⟩,⟨⟨Z237,Z3830,(R Z7184 u46 46),Z237⟩,⟨Z1179,Z4692,Z1179,Z1179⟩,⟨Z2058,Z5719,Z2058,Z2058⟩,⟨(R u117 Z2845 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z453,(R Z4025 u78 78),(R (R Z7367 u31 31) u47 47),Z453⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z4859 u78 78) u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2263,(R Z5791 u109 109),Z2263,Z2263⟩,⟨(R u57 Z3001 57),Z6738,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4472,(R (R (R Z7659 u31 31) u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1734,(R Z5273 u106 106),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5958,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,Z6909,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,Z7080,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z4620,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z5659,Z1970,Z1970⟩,⟨(R u117 Z2738 117),Z6302,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z317,Z3866,(R (R Z7237 u64 64) u128 128),Z317⟩,⟨Z1235,Z4730,Z1235,Z1235⟩,⟨Z2080,Z5741,Z2080,Z2080⟩,⟨Z2901,(R Z6556 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R Z541 u79 79),(R Z4045 u78 78),Z7412,(R Z541 u79 79)⟩,⟨(R Z1446 u96 96),(R Z4875 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2292 u106 106),(R Z5817 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,Z6774,Z3094,Z3094⟩⟩,⟨⟨(R u32 Z770 32),Z4498,Z7707,(R u32 Z770 32)⟩,⟨Z1799,Z5296,Z1799,Z1799⟩,⟨Z2601,(R (R Z6028 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3462,Z6932,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R Z7128 u31 31),(R u68 Z160 68)⟩,⟨(R u86 Z1116 86),(R Z4643 u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2003 u47 47),Z5676,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2755 53),Z6354,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3894 u78 78),Z7293,(R u4 Z352 4)⟩,⟨Z1310,(R Z4787 u78 78),Z1310,Z1310⟩,⟨(R Z2159 u46 46),(R Z5759 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2927 57),(R Z6642 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4230,(R Z7453 u31 31),(R u68 Z583 68)⟩,⟨(R u32 Z1516 32),(R Z4891 u78 78),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2435,(R Z5835 u109 109),Z2435,Z2435⟩,⟨Z3203,(R Z6825 u46 46),Z3203,Z3203⟩⟩,⟨⟨Z859,Z4542,(R (R (R Z7765 u46 46) u64 64) u128 128),Z859⟩,⟨(R u4 Z1836 4),Z5357,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2660 u123 123),Z6110,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3550,(R Z6979 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3789,(R Z7159 u46 46),(R u1 Z176 1)⟩,⟨Z1141,Z4671,Z1141,Z1141⟩,⟨Z2028,Z5699,Z2028,Z2028⟩,⟨(R u53 Z2807 53),Z6418,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4005 u78 78),(R Z7328 u46 46),(R u1 Z395 1)⟩,⟨Z1337,(R Z4842 u78 78),Z1337,Z1337⟩,⟨Z2230,(R Z5775 u106 106),Z2230,Z2230⟩,⟨(R u57 Z2948 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4282 u109 109),(R (R Z7511 u64 64) u128 128),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u1 Z1666 1),Z5207,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z5858,Z2482,Z2482⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z6878 u46 46) u47 47),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z924,(R Z4568 u106 106),(R (R Z7802 u64 64) u128 128),Z924⟩,⟨(R u53 Z1877 53),(R Z5381 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2690,Z6178,Z2690,Z2690⟩,⟨Z3615,(R (R Z7026 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R Z7034 u47 47),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R Z4574 u106 106),(R (R Z7811 u64 64) u128 128),(R Z942 u27 27)⟩,⟨(R u53 Z1891 53),(R Z5394 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2698,Z6214,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z202 65),Z3801,(R (R Z7167 u46 46) u47 47),(R u65 Z202 65)⟩,⟨Z1160,Z4678,Z1160,Z1160⟩,⟨Z2035,Z5705,Z2035,Z2035⟩,⟨(R u53 Z2818 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4012 u78 78) u106 106),(R (R Z7342 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u91 Z1369 91),(R Z4848 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2240 u123 123),(R Z5780 u106 106),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2953 57),(R (R Z6709 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z657,Z4298,(R (R Z7577 u64 64) u128 128),Z657⟩,⟨(R u65 Z1698 65),(R Z5258 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z5863,Z2491,Z2491⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,Z7066,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z4602,(R (R Z7837 u46 46) u47 47),(R u4 Z989 4)⟩,⟨Z1954,Z5412,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z6270,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z253 u22 22),Z3837,(R Z7193 u31 31),(R Z253 u22 22)⟩,⟨(R u32 Z1200 32),Z4705,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2066,(R Z5725 u109 109),Z2066,Z2066⟩,⟨Z2859,Z6514,Z2859,Z2859⟩⟩,⟨⟨Z466,(R Z4030 u78 78),(R Z7384 u46 46),Z466⟩,⟨(R u32 Z1407 32),(R (R Z4864 u78 78) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2268,Z5802,Z2268,Z2268⟩,⟨Z3052,(R Z6744 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R (R u15 Z726 15) u31 31),Z4478,(R Z7670 u47 47),(R (R u15 Z726 15) u31 31)⟩,⟨Z1761,Z5283,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5982,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z6917,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3722,(R Z7091 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4628 u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1975,(R (R Z5664 u106 106) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z6322,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3876,(R (R Z7261 u31 31) u46 46),(R Z332 u79 79)⟩,⟨(R u121 Z1270 121),(R Z4773 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z5747,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2909 u128 128),(R Z6578 u31 31),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4206,Z7434,(R u4 Z555 4)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z4880 u78 78) u109 109),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5823 u109 109),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R Z3102 u123 123),Z6783,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4510,(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1815,Z5306,Z1815,Z1815⟩,⟨Z2610,Z6050,Z2610,Z2610⟩,⟨Z3489,Z6938,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3761,(R (R Z7136 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u86 Z1122 86),(R Z4648 u109 109),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2010,(R Z5682 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2780 117),Z6376,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3966,(R Z7298 u31 31),(R u68 Z367 68)⟩,⟨Z1317,(R Z4792 u78 78),Z1317,Z1317⟩,⟨(R Z2210 u47 47),(R (R Z5764 u106 106) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2933 121),(R Z6658 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4246,(R Z7464 u46 46),(R u68 Z592 68)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z4896 u78 78),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z5842,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R Z3208 u128 128),(R Z6844 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z887 u22 22),Z4551,(R (R Z7779 u31 31) u47 47),(R Z887 u22 22)⟩,⟨(R u68 Z1853 68),Z5364,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6130,Z2668,Z2668⟩,⟨Z3569,(R (R Z7000 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7038,(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z4582 u106 106),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u91 Z958 91)⟩,⟨(R u117 Z1909 117),Z5399,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2704,(R (R Z6230 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z212 65),Z3808,(R (R Z7172 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1165,Z4682,Z1165,Z1165⟩,⟨Z2040,(R (R Z5709 u106 106) u109 109),Z2040,Z2040⟩,⟨(R u53 Z2822 53),Z6462,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4017 u78 78) u109 109),Z7356,(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),(R Z4852 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2245,(R Z5784 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2973 121),Z6716,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z664,Z4306,(R Z7615 u47 47),Z664⟩,⟨Z1712,Z5264,Z1712,Z1712⟩,⟨(R Z2501 u128 128),Z5867,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3352,(R Z6897 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z7072,Z35⟩,⟨(R u68 Z1004 68),Z4609,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1961,Z5416,Z1961,Z1961⟩,⟨(R u53 Z2728 53),(R Z6282 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3854,(R Z7198 u46 46),(R Z276 u78 78)⟩,⟨(R u86 Z1211 86),Z4713,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2071,(R Z5729 u109 109),Z2071,Z2071⟩,⟨(R Z2880 u64 64),(R (R Z6530 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4037 u78 78),(R (R Z7392 u46 46) u47 47),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1422 91),(R (R Z4868 u78 78) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,Z5808,Z2276,Z2276⟩,⟨(R Z3073 u64 64),Z6749,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z4484 u109 109),(R (R Z7681 u64 64) u128 128),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1765,(R Z5287 u109 109),Z1765,Z1765⟩,⟨Z2579,Z6002,Z2579,Z2579⟩,⟨Z3427,(R Z6923 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R Z7103 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4634 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1981,(R Z5668 u106 106),Z1981,Z1981⟩,⟨(R u117 Z2748 117),(R Z6336 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R Z7275 u47 47),(R u4 Z339 4)⟩,⟨Z1288,(R Z4777 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z5752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4214 u106 106),(R (R Z7443 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z4884 u78 78),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5828 u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3158,Z6788,Z3158,Z3158⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4522 u109 109),(R Z7744 u46 46),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1822 4),Z5310,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z6082,Z2623,Z2623⟩,⟨Z3500,(R (R Z6945 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,Z7145,(R u68 Z169 68)⟩,⟨(R u86 Z1126 86),Z4652,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2018,(R Z5686 u109 109),Z2018,Z2018⟩,⟨(R u117 Z2784 117),Z6394,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3985 u78 78),Z7302,(R u68 Z377 68)⟩,⟨Z1328,(R Z4796 u78 78),Z1328,Z1328⟩,⟨Z2217,(R Z5768 u106 106),Z2217,Z2217⟩,⟨(R u121 Z2941 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z603 15),Z4266,(R Z7476 u47 47),(R u15 Z603 15)⟩,⟨(R u32 Z1623 32),(R Z4900 u78 78),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2472,Z5848,Z2472,Z2472⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z6855 u31 31) u64 64) u128 128),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z4557 u106 106) u109 109),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u86 Z897 86)⟩,⟨(R u68 Z1860 68),(R Z5373 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,(R Z6154 u46 46),Z2672,Z2672⟩,⟨Z3591,(R (R Z7006 u31 31) u47 47),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7053,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4587 u106 106),(R (R Z7822 u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1925,Z5403,Z1925,Z1925⟩,⟨Z2710,Z6238,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R Z7179 u31 31),(R u65 Z219 65)⟩,⟨Z1175,Z4689,Z1175,Z1175⟩,⟨Z2053,(R Z5715 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2836 117),(R Z6482 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,(R Z4021 u78 78),(R Z7362 u31 31),Z440⟩,⟨(R u91 Z1384 91),(R Z4856 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2256,(R Z5788 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2979 121),Z6732,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4311,(R Z7639 u46 46),(R Z675 u46 46)⟩,⟨Z1724,(R (R Z5269 u106 106) u109 109),Z1724,Z1724⟩,⟨(R Z2505 u128 128),Z5871,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3359,Z6905,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,Z7077,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4614,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1966,(R Z5655 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2735 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3861,(R Z7223 u46 46),(R u15 Z301 15)⟩,⟨(R u86 Z1221 86),Z4722,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2077,Z5734,Z2077,Z2077⟩,⟨Z2892,Z6546,Z2892,Z2892⟩⟩,⟨⟨Z523,(R Z4042 u78 78),Z7401,Z523⟩,⟨(R u91 Z1430 91),(R Z4872 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2289 u106 106),Z5813,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3078 u64 64),Z6769,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4494,(R (R Z7687 u64 64) u128 128),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1787,(R Z5291 u109 109),Z1787,Z1787⟩,⟨Z2584,(R Z6018 u47 47),Z2584,Z2584⟩,⟨Z3456,(R Z6928 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3737,Z7118,(R u4 Z156 4)⟩,⟨(R u86 Z1110 86),(R Z4639 u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2000,(R Z5672 u109 109),Z2000,Z2000⟩,⟨(R u117 Z2752 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1300,(R Z4781 u78 78),Z1300,Z1300⟩,⟨Z2145,(R Z5756 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2921 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4221 u109 109),(R Z7450 u47 47),(R u68 Z577 68)⟩,⟨(R u29 Z1510 29),(R Z4888 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5832 u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6792 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4530,(R (R Z7758 u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u4 Z1831 4),Z5354,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,(R (R Z6098 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3539,(R Z6968 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3784,(R (R Z7151 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1130,Z4666,Z1130,Z1130⟩,⟨Z2025,Z5693,Z2025,Z2025⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6406,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z387,(R Z4002 u78 78),(R (R Z7306 u64 64) u128 128),Z387⟩,⟨Z1333,(R (R Z4839 u78 78) u106 106),Z1333,Z1333⟩,⟨Z2224,(R Z5772 u106 106),Z2224,Z2224⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z6686 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4275 u106 106),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5200 u109 109),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5854,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3257,(R (R Z6868 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u86 Z908 86),(R Z4564 u106 106),Z7797,(R u86 Z908 86)⟩,⟨Z1865,(R Z5378 u106 106),Z1865,Z1865⟩,⟨Z2678,(R (R Z6168 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3596,(R (R Z7015 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7062,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4596,(R (R Z7832 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),Z5407,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2716,Z6254,Z2716,Z2716⟩⟩,⟨⟨Z243,Z3831,(R Z7185 u47 47),Z243⟩,⟨Z1181,Z4694,Z1181,Z1181⟩,⟨Z2059,Z5720,Z2059,Z2059⟩,⟨(R u117 Z2846 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z459,(R Z4026 u78 78),(R (R (R Z7369 u31 31) u64 64) u128 128),Z459⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z4860 u78 78) u106 106) u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2264,(R Z5792 u109 109),Z2264,Z2264⟩,⟨(R u57 Z3002 57),(R Z6739 u31 31),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4473 u106 106),Z7660,(R u15 Z706 15)⟩,⟨Z1735,(R Z5274 u106 106),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5962,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,Z6910,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3715,(R (R Z7081 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z4622 u109 109),Z1023,Z1023⟩,⟨Z1971,Z5660,Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z6306,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z323,Z3868,(R Z7245 u47 47),Z323⟩,⟨(R u57 (R u29 Z1242 29) 57),Z4731,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2081,Z5742,Z2081,Z2081⟩,⟨Z2904,Z6562,Z2904,Z2904⟩⟩,⟨⟨Z546,(R Z4046 u78 78),(R (R Z7422 u64 64) u128 128),Z546⟩,⟨(R u29 Z1455 29),(R (R Z4876 u78 78) u109 109),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2293,(R Z5819 u109 109),Z2293,Z2293⟩,⟨Z3098,(R Z6775 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u32 Z772 32),Z4501,(R (R Z7711 u64 64) u128 128),(R u32 Z772 32)⟩,⟨Z1802,Z5300,Z1802,Z1802⟩,⟨Z2602,Z6030,Z2602,Z2602⟩,⟨Z3464,Z6934,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,Z7131,(R u68 Z161 68)⟩,⟨(R u86 Z1117 86),(R Z4644 u109 109),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2004,Z5677,Z2004,Z2004⟩,⟨(R u53 Z2756 53),Z6358,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3911,Z7294,(R u4 Z353 4)⟩,⟨Z1311,(R Z4788 u78 78),Z1311,Z1311⟩,⟨Z2160,(R Z5760 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2928 57),Z6646,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4234,(R Z7456 u31 31),(R u68 Z586 68)⟩,⟨Z1519,(R Z4892 u78 78),Z1519,Z1519⟩,⟨Z2444,(R Z5836 u109 109),Z2444,Z2444⟩,⟨Z3204,(R (R Z6828 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z864,Z4545,(R (R (R Z7767 u47 47) u64 64) u128 128),Z864⟩,⟨(R u4 Z1837 4),Z5359,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2661 u123 123),Z6114,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3563,(R (R Z6981 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3791,(R Z7160 u47 47),(R u1 Z180 1)⟩,⟨(R Z1151 u31 31),Z4672,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2029,Z5700,Z2029,Z2029⟩,⟨(R u53 Z2808 53),Z6422,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4008 u78 78),Z7330,(R u1 Z396 1)⟩,⟨Z1338,(R Z4843 u78 78),Z1338,Z1338⟩,⟨Z2233,(R Z5776 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2949 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4283 u109 109),(R (R Z7521 u64 64) u128 128),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1677 1),Z5247,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2484,Z5859,Z2484,Z2484⟩,⟨(R Z3263 u123 123),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z930,(R Z4569 u106 106),(R Z7805 u47 47),Z930⟩,⟨(R u53 Z1879 53),Z5383,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2692,Z6182,Z2692,Z2692⟩,⟨Z3616,(R Z7027 u46 46),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39083 ok39083)
