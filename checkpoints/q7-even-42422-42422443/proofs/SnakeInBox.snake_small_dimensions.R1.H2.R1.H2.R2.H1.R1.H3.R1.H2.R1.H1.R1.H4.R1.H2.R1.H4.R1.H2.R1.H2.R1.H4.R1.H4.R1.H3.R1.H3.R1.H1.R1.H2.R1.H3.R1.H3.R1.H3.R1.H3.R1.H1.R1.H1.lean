import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s23697 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033171973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1135030259721961556) (lf 15637881001) (lf 15637881001)) (node (lf 15101206729) (lf 7010555458514021908492) (lf 15101206729) (lf 15101206729)) (node (lf 8121131061) (lf 1044956070567280672) (lf 8121131061) (lf 8121131061))) (node (node (lf 81000834017446539126980612) (lf 98959670804526) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337380) (lf 124803965485068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687688) (lf 990883187016384526) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227907) (lf 1044956072580546622) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 112162266251316) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 1044959918455324698) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212065) (lf 990899680093700116) (lf 123710025212065) (lf 123710025212065)) (lf 3375445)) (node (node (lf 10551960982613844508694) (lf 15435874358) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15638012103) (lf 1044959921273897028) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 7010483408616565243930) (lf 892971) (lf 892971)) (lf 1026915281966759980))) (node (node (node (lf 303109) (lf 17046683653) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 123159664394326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972254741) (lf 990906276626694156) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 792724797909237798) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 139646432886830) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 1022413881966198798) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066907) (lf 999920073085534222) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 483355) (lf 981883682867068980) (lf 483355) (lf 483355)) (node (lf 104465954111648) (lf 124805576097828) (lf 104465954111648) (lf 104465954111648)) (node (lf 827491) (lf 990876590483390486) (lf 827491) (lf 827491)) (lf 3244383)) (node (node (lf 12013887651) (lf 9298122885732774887482) (lf 12013887651) (lf 12013887651)) (node (lf 1794251) (lf 1044959923018727518) (lf 1794251) (lf 1794251)) (node (lf 1859787) (lf 990893083426488346) (lf 1859787) (lf 1859787)) (lf 1089582))) (node (node (node (lf 335889) (lf 837764092583657516) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 9298194960918998990938) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038389123694614) (lf 7231799294908138962958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 7231952435987167510576) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 8053751854) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 1022418280415428628) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 7231844334202947633172) (lf 1826911) (lf 1826911)) (lf 3277107)) (node (node (lf 1812111373) (lf 139650057355316) (lf 1812111373) (lf 1812111373)) (node (lf 125907571876035) (lf 1022424879364341808) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229092) (lf 7010510428015306260502) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457387)) (node (node (lf 8412526040113556504708) (lf 13690896460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306960629957) (lf 7674512144379207122956) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 6789149504627947126816) (lf 15906480301) (lf 15906480301)) (lf 102263507550266))) (node (node (node (lf 1646761) (lf 8265105209906579554348) (lf 1646761) (lf 1646761)) (node (lf 3691405347) (lf 138553901154406) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 8191048001141289992206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 936853181466918972) (lf 2089087) (lf 2089087))) (node (node (lf 98966248267908) (lf 15435874350) (lf 98966248267908) (lf 98966248267908)) (node (lf 4094124085) (lf 1022425977131155478) (lf 4094124085) (lf 4094124085)) (node (lf 17114603743) (lf 7010555462912068419604) (lf 17114603743) (lf 17114603743)) (lf 3506491)) (node (node (lf 2214780943) (lf 8053751862) (lf 2214780943) (lf 2214780943)) (node (lf 15503909063) (lf 118753900298300) (lf 15503909063) (lf 15503909063)) (node (lf 9076870067985174806694) (lf 999881586957058070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391869)) (node (node (lf 7046766631) (lf 981902372551442516) (lf 7046766631) (lf 7046766631)) (node (lf 16040648847) (lf 8559982881516640485388) (lf 16040648847) (lf 16040648847)) (node (lf 2007267) (lf 855771894291857440) (lf 2007267) (lf 2007267)) (lf 1008923970718318597)))) (node (node (node (node (lf 1138823) (lf 1144037459715145824) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 15435874388) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 7231952416195958210572) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 792723698397610020) (lf 7852564565) (lf 7852564565))) (node (node (lf 774698310208405636) (lf 1135006070465789998) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740197) (lf 1022425976460066828) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866572952) (lf 990888684574605326) (lf 123159866572952) (lf 123159866572952)) (node (lf 3514795) (lf 990910678565584966) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 12080283700) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 1022418281220735008) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 8560262109091584475156) (lf 15101321377) (lf 15101321377)) (lf 3359063)) (node (node (lf 270361) (lf 16912449590) (lf 270361) (lf 270361)) (node (lf 14564335817) (lf 1044959921408114758) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 7969714100451206758426) (lf 811083) (lf 811083)) (lf 94566926450732))) (node (node (node (lf 1351813) (lf 138546787581957) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 1026938370838528086) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974708232082422267924) (lf 6493920524759159963662) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 7010591501604692099110) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 12482723886) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 1022425976594284558) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 675621311992741908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178789)) (node (node (lf 6107127819) (lf 123157382692916) (lf 6107127819) (lf 6107127819)) (node (lf 13356277955) (lf 124809335046180) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 6493974572352735019030) (lf 1892579) (lf 1892579)) (lf 3440993)) (node (node (lf 88253503491431971867082756) (lf 9298140900131284402234) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 7010402336126691033100) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 999883785980313626) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 139646432821255))) (node (node (node (lf 1253511) (lf 7896044227642150830124) (lf 1253511) (lf 1253511)) (node (lf 11215841098488869093392) (lf 9372081016405773746266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 990874390923231246) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089211) (lf 990896383437815856) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 1008923970718318638) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1022431474555158548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 8560009907512451268628) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 4093911061) (lf 981886979388424246) (lf 4093911061) (lf 4093911061)) (node (lf 1026930679425286276) (lf 124809335144496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 990888685111476246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391859)) (node (node (lf 56628003282983) (lf 9298122895628379537484) (lf 56628003282983) (lf 56628003282983)) (node (lf 8117504253868195217548) (lf 5682272791614206427148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 990883188224344096) (lf 8523735087) (lf 8523735087)) (lf 1008918475777507404))) (node (node (node (lf 10403029131) (lf 9371909854331165917228) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 139654889193596) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 720654009731645454) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544365527102) (lf 120959432949820) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118207768879251) (lf 17046683694) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 1022439171270885398) (lf 8389107771) (lf 8389107771)) (node (lf 17114587351) (lf 7674674278363839266836) (lf 17114587351) (lf 17114587351)) (lf 3178821)) (node (node (lf 6375612431) (lf 14362001462) (lf 6375612431) (lf 6375612431)) (node (lf 5436416071) (lf 124809468690492) (lf 5436416071) (lf 5436416071)) (node (lf 66527500754985) (lf 990896381692985366) (lf 66527500754985) (lf 66527500754985)) (lf 3506557)) (node (node (lf 3825606697) (lf 14362001492) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074081079438) (lf 720652910220017676) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023635) (lf 999887084515196960) (lf 2023635) (lf 2023635)) (lf 1035945570965700694)))) (node (node (node (node (lf 1335435) (lf 15301927012) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 17046683732) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 120955674787852) (lf 6107586579) (lf 6107586579)) (node (lf 16980549813) (lf 7674674287159932289060) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 5637586990) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319140) (lf 1022439170599796748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696389844702937114) (lf 855761998687207438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 1044956073788506192) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 8043744285419708792884) (lf 10805780629) (lf 10805780629)) (node (lf 1564857) (lf 1022431475360464928) (lf 1564857) (lf 1564857)) (node (lf 15101305041) (lf 6125012669280108625942) (lf 15101305041) (lf 15101305041)) (lf 3178841)) (node (node (lf 6509830161) (lf 112162668904506) (lf 6509830161) (lf 6509830161)) (node (lf 6107537483) (lf 1044959922079203408) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 738675005310926874) (lf 1958125) (lf 1958125)) (lf 102258474074119))) (node (node (node (lf 188423) (lf 963864884029014060) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 139652339056726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 990873291411587086) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528306077753) (lf 891803990382575654) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14026940559) (lf 963882476215304238) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 1022439170734014478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218715) (lf 693635710502256660) (lf 139103322218715) (lf 139103322218715)) (lf 3309863)) (node (node (lf 102264984453258) (lf 8486529193584326639668) (lf 102264984453258) (lf 102264984453258)) (node (lf 8338874188302428700867) (lf 1022418281623388198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 7231844335302459260950) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531337228) (lf 5682263784414951669772) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501005) (lf 990896381961420826) (lf 8389501005) (lf 8389501005)) (lf 12080685108))) (node (node (node (lf 1253509) (lf 837764096744439852) (lf 1253509) (lf 1253509)) (node (lf 11879686289) (lf 15033368672) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 6125012664882062114830) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756268) (lf 855785088431390776) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161240211) (lf 14630469678) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 1044959918052671508) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 7674584206371291693076) (lf 6376087639) (lf 6376087639)) (lf 3178809)) (node (node (lf 1279055281669750804) (lf 1135009369000722486) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 12027664485213765386246) (lf 1022435875017654328) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805726957799) (lf 990893083158052886) (lf 135805726957799) (lf 135805726957799)) (lf 3375481)) (node (node (lf 1035920284480454790) (lf 125358016593996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 7010438364923710062604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 7674638256163890004000) (lf 974965) (lf 974965)) (lf 123154362794068))) (node (node (node (lf 11476787339) (lf 123156845821996) (lf 11476787339) (lf 11476787339)) (node (lf 837768498751226002) (lf 1022398488668962828) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426865737) (lf 7674566188674247294990) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114718431) (lf 122060555403324) (lf 17114718431) (lf 17114718431))) (node (node (lf 117657878806662) (lf 12080037940) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107757) (lf 1022413882771505178) (lf 8389107757) (lf 8389107757)) (node (lf 53332690018337) (lf 882786895388966932) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 6375563287) (lf 1135026961187029046) (lf 6375563287) (lf 6375563287)) (node (lf 5973286981) (lf 1022435875420307518) (lf 5973286981) (lf 5973286981)) (node (lf 128108541542600) (lf 8191327228716233981974) (lf 128108541542600) (lf 128108541542600)) (lf 3408255)) (node (node (lf 11879653543) (lf 1035947767908483156) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 990879888347234316) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8191210140623480274976) (lf 1859795) (lf 1859795)) (lf 117655797940229)))) (node (node (node (node (lf 1597603) (lf 1089656) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 119861129461846) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 990896381021896716) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 120957285400612) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731791) (lf 126450682740782) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296204436) (lf 1022401787338113038) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610379350219) (lf 7969849201842958352398) (lf 122610379350219) (lf 122610379350219)) (lf 3244301)) (node (node (lf 14563942553) (lf 9371909858729212428340) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 1044959918857977888) (lf 12416589985) (lf 12416589985)) (node (lf 123709622460577) (lf 7231817313704694988822) (lf 123709622460577) (lf 123709622460577)) (lf 3440987)) (node (node (lf 11208532131) (lf 1135009369000935482) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1044959922616074328) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 792718200839471130) (lf 1958115) (lf 1958115)) (lf 125353251864622))) (node (node (node (lf 1237127) (lf 8264952087519248678956) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 9298167939321234718810) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038939215151174) (lf 6493929531958414721038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466033208) (lf 8191210143922015158310) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879587985) (lf 119852807913518) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 1022405086275698708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138553499295962) (lf 6493974571253223391252) (lf 138553499295962) (lf 138553499295962)) (lf 3457327)) (node (node (lf 981886983751221386) (lf 126455917625396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042086981) (lf 1022435873809694758) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 990879889018322966) (lf 130307766132901) (lf 130307766132901)) (lf 3359079)) (node (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301381) (lf 6789068428839538032652) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 999920073890840602) (lf 15906676941) (lf 15906676941)) (lf 1089590))) (node (node (node (lf 1384593) (lf 963864884029325356) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 15301804132) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 7305604285601620901902) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 990896383974686776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5704687637) (lf 123153356161070) (lf 5704687637) (lf 5704687637)) (node (lf 1126004372998013082) (lf 1022413882503069718) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195735) (lf 7231871355800711905300) (lf 123710025195735) (lf 123710025195735)) (lf 3359035)) (node (node (lf 2214813719) (lf 1144026463994478646) (lf 2214813719) (lf 2214813719)) (node (lf 14430052551) (lf 124807320944700) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266394310) (lf 891795194289553430) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553)) (node (node (lf 1384489) (lf 13691191372) (lf 1384489) (lf 1384489)) (node (lf 14966988943) (lf 6789095450437302304780) (lf 14966988943) (lf 14966988943)) (node (lf 974899) (lf 828750296393383968) (lf 974899) (lf 974899)) (lf 1106004))) (node (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 1022407284762116108) (lf 33538930286629) (lf 33538930286629)) (node (lf 103971162662587912732344344) (lf 8560009904213916385294) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089185) (lf 8560226103384309628990) (lf 2089185) (lf 2089185))) (node (node (lf 3825410071) (lf 102266661453876) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 1022425977399590938) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 999880487445430292) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457357)) (node (node (lf 4228046863) (lf 1135030259721961526) (lf 4228046863) (lf 4228046863)) (node (lf 7047159881) (lf 1022431477776384068) (lf 7047159881) (lf 7047159881)) (node (lf 128108407095464) (lf 6125039693076896153626) (lf 128108407095464) (lf 128108407095464)) (lf 3539327)) (node (node (lf 12416524453) (lf 1026943867054456916) (lf 12416524453) (lf 12416524453)) (node (lf 1513262256791060496) (lf 7674584201973245181964) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2007157) (lf 990910676015448096) (lf 2007157) (lf 2007157)) (lf 1008926172358901850))))) (node (node (node (node (node (lf 1138821) (lf 15033171975) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1144037459110920276) (lf 3154485291) (lf 3154485291)) (node (lf 15101206673) (lf 990888684440387596) (lf 15101206673) (lf 15101206673)) (node (lf 8389566565) (lf 8560289137286418513952) (lf 8389566565) (lf 8389566565))) (node (node (lf 112709673787531) (lf 837768490630152238) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 855760901658624012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905540248) (lf 792711603769704462) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260675) (lf 7969930296323065118788) (lf 3260675) (lf 3260675))) (node (node (lf 3825475609) (lf 963869282075836468) (lf 3825475609) (lf 3825475609)) (node (lf 69823216672815) (lf 1022407286104293408) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179345) (lf 8560226080294565445652) (lf 123710025179345) (lf 123710025179345)) (lf 3391829)) (node (node (lf 10551960982613844508686) (lf 126451891093558) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14027399365) (lf 1022435875957178438) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 7231844337501482516506) (lf 909411) (lf 909411)) (lf 11543814188))) (node (node (node (lf 565253) (lf 17046741118) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 9298167937122211463254) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 990910674673270796) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 990888686185218086) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 963872580610506798) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 1022418280012775438) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245001371) (lf 8560289127390813863950) (lf 122610245001371) (lf 122610245001371)) (lf 3408159)) (node (node (lf 745499) (lf 9371927873127721943092) (lf 745499) (lf 745499)) (node (lf 1597507) (lf 1022421580024102948) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 8191048005539336503318) (lf 843875) (lf 843875)) (lf 3318163)) (node (node (lf 1351717) (lf 8265123232001670463546) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 5903597691702104670220) (lf 1663115) (lf 1663115)) (node (lf 1859755) (lf 855768595756974106) (lf 1859755) (lf 1859755)) (lf 1105966))) (node (node (node (lf 598033) (lf 11543167020) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 14630715482) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110882003) (lf 7305586271203111387150) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007707) (lf 8560118009296671146032) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 138546787287086) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 124804502355988) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7674566191972782178324) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 4093861909) (lf 1144013269855305780) (lf 4093861909) (lf 4093861909)) (node (lf 125907840311491) (lf 1022425978875985968) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 990883187553255446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 112158239785036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121509793800333) (lf 990873291277369356) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 747685503100567584) (lf 1957999) (lf 1957999)) (lf 12483338298))) (node (node (node (lf 7379454317793767374980) (lf 8412679162496524402732) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691405331) (lf 139653412798566) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 6125039686479826386958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 120959030247484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 1135033558256893998) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 1022431474689376278) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070935) (lf 990888684977258516) (lf 14967070935) (lf 14967070935)) (lf 3522875)) (node (node (lf 4228128791) (lf 138546787287094) (lf 4228128791) (lf 4228128791)) (node (lf 8486466154191170060422) (lf 124809065988156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1044917583901851670) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 3288670245) (lf 1008923970718318676) (lf 3288670245) (lf 3288670245)) (node (lf 16040845455) (lf 6125039685380314759180) (lf 16040845455) (lf 16040845455)) (node (lf 2007251) (lf 936836688792485920) (lf 2007251) (lf 2007251)) (lf 1008923973201428566)))) (node (node (node (node (lf 1204359) (lf 1035953267547095140) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 1135033558256894036) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 855760899175579660) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 8560081973902582349860) (lf 7852564533) (lf 7852564533))) (node (node (lf 918813498284261508) (lf 1144013269854748718) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 1022431474018287628) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8191147080333092323342) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 990910679236673616) (lf 3383707) (lf 3383707))) (node (node (lf 10805780631) (lf 98964100251700) (lf 10805780631) (lf 10805780631)) (node (lf 17047216314) (lf 124805307662368) (lf 17047216314) (lf 17047216314)) (node (lf 123709890961617) (lf 999920073488187412) (lf 123709890961617) (lf 123709890961617)) (lf 3408215)) (node (node (lf 270353) (lf 17046683702) (lf 270353) (lf 270353)) (node (lf 15638077641) (lf 1022435876628267088) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 990879889286758426) (lf 811051) (lf 811051)) (lf 8925921326))) (node (node (node (lf 1613957) (lf 810742494416715820) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 126458199326806) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 666610814203101198) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 990893084231794726) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956877) (lf 102262634922030) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 1022431474152505358) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 990874391325884436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 6107389979) (lf 1008905280631341108) (lf 6107389979) (lf 6107389979)) (node (lf 13624713411) (lf 1022439172210409508) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 6789122477532624715798) (lf 1859779) (lf 1859779)) (lf 3490145)) (node (node (lf 88255274414891845003001860) (lf 123157785346106) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 7674485122781442850828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1044919782925107226) (lf 1941613) (lf 1941613)) (lf 139647037456430))) (node (node (node (lf 1384583) (lf 8043618180232095678508) (lf 1384583) (lf 1384583)) (node (lf 1369121227842846736) (lf 125359358771296) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881943) (lf 8191029986742780477454) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 8191210149419573297200) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 14362001454) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1022435872601735188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338135) (lf 6493992585651732906004) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 4093911053) (lf 1008908577555300406) (lf 4093911053) (lf 4093911053)) (node (lf 1026932878448541828) (lf 1044959919931719728) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 8191147084731138834454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)) (node (node (lf 56628540203047) (lf 119860458373196) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707800064226900869260) (lf 5903633720499123699724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 8191102054232423186464) (lf 17114718439) (lf 17114718439)) (lf 13691314252))) (node (node (node (lf 11476770955) (lf 8265123224305089069100) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 1144052852273938552) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 7010483402019495477262) (lf 66526426882133) (lf 66526426882133)) (node (lf 115457101795695841518534718) (lf 120959567183932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 83573018345606) (lf 139646433427502) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094074925) (lf 1044959918186889238) (lf 4094074925) (lf 4094074925)) (node (lf 1144037465621479638) (lf 990893083023835156) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195205)) (node (node (lf 6375858209) (lf 1144031961552699446) (lf 6375858209) (lf 6375858209)) (node (lf 5973286983) (lf 127558583386172) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 8191210135125922136086) (lf 66527500738633) (lf 66527500738633)) (lf 3539325)) (node (node (lf 7046832169) (lf 117655797940308) (lf 7046832169) (lf 7046832169)) (node (lf 1071978771065159822) (lf 7010483400919983849484) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023603) (lf 1044923081459990560) (lf 2023603) (lf 2023603)) (lf 1035945571099918422)))) (node (node (node (node (lf 1597579) (lf 15435874309) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 139646433427540) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698602707) (lf 999876089398919180) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 8560118002699601379364) (lf 16443547829) (lf 16443547829))) (node (node (lf 79174434898054) (lf 117653515976750) (lf 79174434898054) (lf 79174434898054)) (node (lf 1098979476296319124) (lf 1044959917515800588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696388194831515674) (lf 120955809005582) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 999920078051590232) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 8265105214304626065460) (lf 12416393365) (lf 12416393365)) (node (lf 12819243169) (lf 1022435873407041568) (lf 12819243169) (lf 12819243169)) (node (lf 123709890896033) (lf 6493947550754970746902) (lf 123709890896033) (lf 123709890896033)) (lf 3277145)) (node (node (lf 123156108083344) (lf 1008908577555513402) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107521091) (lf 124809335472216) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 7969732114849716273178) (lf 1941731) (lf 1941731)) (lf 112159112134702))) (node (node (node (lf 319495) (lf 1035922479140683820) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 9372081014206750490710) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 5682272792713718054926) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 936839987327369254) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715085) (lf 1035940071326973998) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 1044959917650018318) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 990876590349172756) (lf 139103053766861) (lf 139103053766861)) (lf 3440941)) (node (node (lf 119857170497674) (lf 125356405981236) (lf 119857170497674) (lf 119857170497674)) (node (lf 1613893) (lf 124805710315558) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 7305631311597431685142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424613)) (node (node (lf 125906229436579) (lf 126456320278586) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082829) (lf 5903624713299868942348) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 8191210137324945391642) (lf 8389500973) (lf 8389500973)) (lf 12080021511))) (node (node (node (lf 1384581) (lf 9297996777246626889772) (lf 1384581) (lf 1384581)) (node (lf 97318323159184) (lf 138553498501216) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609976631447) (lf 6493947546356924235790) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020088513050675347516) (lf 936849882932019256) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1220629) (lf 119854821228590) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1022401787874983958) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604059) (lf 6494001592850987663380) (lf 8523604059) (lf 8523604059)) (lf 3227961)) (node (node (lf 1279055281669750796) (lf 1144016568389681206) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12027736542807803314182) (lf 124809335210040) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777095) (lf 8191183113528157863958) (lf 131407277777095) (lf 131407277777095)) (lf 3408249)) (node (node (lf 1035920284480454790) (lf 9371972922318135263308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14966988999) (lf 990874390789013516) (lf 14966988999) (lf 14966988999)) (node (lf 958547) (lf 7969786161343779700768) (lf 958547) (lf 958547)) (lf 688133))) (node (node (node (lf 13624270987) (lf 9298167914032467279916) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1022399588180606988) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 7969714093854136991758) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114587327) (lf 127558113624124) (lf 17114587327) (lf 17114587327))) (node (node (lf 1253401) (lf 98964100005940) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1022418280818081818) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 936830091722719252) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 4228079631) (lf 1035951066443415606) (lf 4228079631) (lf 4228079631)) (node (lf 7047028805) (lf 120959030550590) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542568) (lf 999920073622405142) (lf 128108541542568) (lf 128108541542568)) (lf 3441023)) (node (node (lf 12416524455) (lf 14630469716) (lf 12416524455) (lf 12416524455)) (node (lf 1513262256791060552) (lf 8191075021639542636556) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1859763) (lf 7969930276531855818784) (lf 1859763) (lf 1859763)) (lf 117656670634070)))) (node (node (node (node (lf 7158066364012550996100) (lf 1106040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 9298140915524447191126) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 8191210129628363997196) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 7674701308757696561188) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473615) (lf 442414) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930803) (lf 1022405085873045518) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610379350171) (lf 990896381156114446) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 14564139161) (lf 8265123228703135580212) (lf 14564139161) (lf 14564139161)) (node (lf 1515697) (lf 1022408385884373028) (lf 1515697) (lf 1515697)) (node (lf 15101272225) (lf 7305604289999667413014) (lf 15101272225) (lf 15101272225)) (lf 3473755)) (node (node (lf 11476967587) (lf 8043744288718243676218) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 122060555444318) (lf 14698520779) (lf 14698520779)) (node (lf 2056431) (lf 7010555466210603302938) (lf 2056431) (lf 2056431)) (lf 126452763508782))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 125358956118106) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215151126) (lf 6789077437138304417806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 990910676418101286) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14027071633) (lf 123151745450030) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 1022407285298987028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1135030266232520908) (lf 6789122476433113088020) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211569)) (node (node (lf 2214813717) (lf 9371981916323250487348) (lf 2214813717) (lf 2214813717)) (node (lf 97926090784102505085681668) (lf 124809335062566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 8191075027137100775446) (lf 134705812644037) (lf 134705812644037)) (lf 3408231)) (node (node (lf 6641602578041397330052) (lf 1144016568390189114) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724033677) (lf 666609714691473420) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 8560289133987883630618) (lf 15906676909) (lf 15906676909)) (lf 8926462006))) (node (node (node (lf 1646737) (lf 11543412780) (lf 1646737) (lf 1646737)) (node (lf 3557187619) (lf 138553766936676) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571270) (lf 7674539167076483022862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549853) (lf 8191210153817619808312) (lf 16980549853) (lf 16980549853))) (node (node (lf 810731505810817156) (lf 1135030259721961518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126002723126591642) (lf 124804636573718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321435) (lf 8191102047635353419796) (lf 15101321435) (lf 15101321435)) (lf 3391803)) (node (node (lf 2214813711) (lf 119852807913526) (lf 2214813711) (lf 2214813711)) (node (lf 14430036163) (lf 124807723647036) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394278) (lf 936831191234347030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)) (node (node (lf 2751782949) (lf 138552156323916) (lf 2751782949) (lf 2751782949)) (node (lf 14966939791) (lf 693631312455745548) (lf 14966939791) (lf 14966939791)) (node (lf 679987) (lf 7231952427191074488352) (lf 679987) (lf 679987)) (lf 138547391594580))) (node (node (node (lf 3020038157) (lf 11543707692) (lf 3020038157) (lf 3020038157)) (node (lf 33538930286613) (lf 1022408384273760268) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297584074776) (lf 747675607495917582) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072801) (lf 990910678028714046) (lf 2072801) (lf 2072801))) (node (node (lf 5972893719) (lf 837768494790950964) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 1022431474957811738) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457250336) (lf 1044916484390223892) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 6375530511) (lf 1144037459110920246) (lf 6375530511) (lf 6375530511)) (node (lf 13490512069) (lf 1022435875822960708) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 6493974574551758274586) (lf 909421) (lf 909421)) (lf 94566925844524)) (node (node (lf 15637749925) (lf 1035951066443415636) (lf 15637749925) (lf 15637749925)) (node (lf 1513262256791027728) (lf 747674507984289804) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8389599349) (lf 8191327234213792120864) (lf 8389599349) (lf 8389599349)) (lf 14630469637))))) (node (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 15301640276) (lf 3959791659) (lf 3959791659)) (node (lf 1008921229187940496) (lf 828739301277106188) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566549) (lf 8560036937906308562980) (lf 8389566549) (lf 8389566549))) (node (node (lf 112711552835723) (lf 98961684070446) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568007182266614972436) (lf 1022421578413490188) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123159866687640) (lf 7010555459613533536270) (lf 123159866687640) (lf 123159866687640)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 1008905279020630068) (lf 5972959257) (lf 5972959257)) (node (lf 8523341879) (lf 1022408385615937568) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 990910675210141716) (lf 15101321433) (lf 15101321433)) (lf 3424597)) (node (node (lf 10551960982613441822734) (lf 1144040757645852726) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14564270277) (lf 124809335324742) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 7305631313796454940698) (lf 909387) (lf 909387)) (lf 11543085063))) (node (node (node (lf 1155205) (lf 17046683655) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 8486529212276024311894) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 999920072951316492) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 8560081975002093977638) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 981886979388424238) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 124804099702798) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 5903633724897170210836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490079)) (node (node (lf 6107389979) (lf 8412724202890844700724) (lf 6107389979) (lf 6107389979)) (node (lf 4765294659) (lf 1022424878559035428) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 8559982887014198624278) (lf 811043) (lf 811043)) (lf 3375457)) (node (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 6124958620587021942796) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 972862187813437466) (lf 2056363) (lf 2056363)) (lf 8926461998))) (node (node (node (lf 79791760605869320014184452) (lf 1144008871808253996) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 7674521152677973508110) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007675) (lf 855780690384879664) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 139646433132590) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 1022424877485293588) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 990879888884105236) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 4093861901) (lf 102260219002934) (lf 4093861901) (lf 4093861901)) (node (lf 918844288368394372) (lf 1022431476434206768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 8191102048734865047574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 30239321546787) (lf 8486466156383682871372) (lf 30239321546787) (lf 30239321546787)) (node (lf 130306960629901) (lf 8191020978444014092300) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 7010510433512864399392) (lf 8523735143) (lf 8523735143)) (lf 102263507845178))) (node (node (node (lf 1812045835) (lf 117659287601196) (lf 1812045835) (lf 1812045835)) (node (lf 92484965266054652776169490) (lf 16912449656) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798001593970114710) (lf 6493974567954688507918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 999903577189630012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5838921751) (lf 983086) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 1022435872735952918) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612375) (lf 828743699323617300) (lf 140202699612375) (lf 140202699612375)) (lf 3350935)) (node (node (lf 6375612439) (lf 139646433132598) (lf 6375612439) (lf 6375612439)) (node (lf 1646665) (lf 14764761148) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 7674701301061115166742) (lf 66527500755045) (lf 66527500755045)) (lf 3441021)) (node (node (lf 3825541157) (lf 1026938369496236116) (lf 3825541157) (lf 3825541157)) (node (lf 1071978771065159878) (lf 6493974566855176880140) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007219) (lf 972865486348320800) (lf 2007219) (lf 2007219)) (lf 1008923973335646294)))) (node (node (node (node (lf 1335431) (lf 1035953267681312868) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 983124) (lf 11611234443) (lf 11611234443)) (node (lf 6107619411) (lf 936825693676208140) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 828752495416639524) (lf 7852433461) (lf 7852433461))) (node (node (lf 918828891447050372) (lf 102258474139694) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 1022435872064864268) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002698) (lf 7010591488410552565774) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 8560262142076933308496) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 1135006070466052148) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 1022424878290599968) (lf 12819308721) (lf 12819308721)) (node (lf 15101305049) (lf 1044956069761974292) (lf 15101305049) (lf 15101305049)) (lf 3424599)) (node (node (lf 794657) (lf 139646433427510) (lf 794657) (lf 794657)) (node (lf 15638143177) (lf 124809335406672) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 8191075029336124031002) (lf 614443) (lf 614443)) (lf 3624255495))) (node (node (node (lf 1105927) (lf 94561624244268) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 14362280022) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486509076) (lf 7010429358823966933006) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715087) (lf 1135009369000722478) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 1022435872199081998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 5903651739295679725588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 120409073868947) (lf 9298167918430513791028) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1044959919126413348) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 720658407778156566) (lf 1859747) (lf 1859747)) (lf 3514795)) (node (node (lf 88255274414894044227608580) (lf 1008908579166224442) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12249124497688531386436) (lf 990869992742436876) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 7674701303260138422298) (lf 8389501029) (lf 8389501029)) (lf 1008905281637974068))) (node (node (node (lf 1646727) (lf 8264979109117012951084) (lf 1646727) (lf 1646727)) (node (lf 1369121227708629008) (lf 126458870415456) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804250415303) (lf 8559964868217642598414) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 990906279042613296) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 117655797940270) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 120956211978260) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523620447) (lf 738671706776043540) (lf 8523620447) (lf 8523620447)) (lf 3408183)) (node (node (lf 4093812749) (lf 12482723894) (lf 4093812749) (lf 4093812749)) (node (lf 1026932878649892996) (lf 124806918275128) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214755541699262988326) (lf 828744798835245078) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506547)) (node (node (lf 88859811120682653817520134) (lf 8412724216084984234060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 6124994649384040972300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958119) (lf 6789194540624220913696) (lf 1958119) (lf 1958119)) (lf 117656670355540))) (node (node (node (lf 13624254603) (lf 119858310889516) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 124805308178464) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 7231844330904412749838) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783967) (lf 120960238354492) (lf 17114783967) (lf 17114783967))) (node (node (lf 963853893275631750) (lf 837768490630168628) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 1022405086678351898) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 8191183112428646236180) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 1812127759) (lf 1008926169741606966) (lf 1812127759) (lf 1812127759)) (node (lf 7047028807) (lf 1022424880303865918) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 990900779739562006) (lf 66527500738601) (lf 66527500738601)) (lf 3359103)) (node (node (lf 7046897705) (lf 1135024762163740756) (lf 7046897705) (lf 7046897705)) (node (lf 1071978771065127054) (lf 7674566187574735667212) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056419) (lf 7969849211738563002400) (lf 2056419) (lf 2056419)) (lf 14362386518)))) (node (node (node (node (lf 1335443) (lf 15436128358) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1144052852273938516) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1044912086343712780) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 936838887815741476) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 119852807667758) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1022398488803180558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825607806998102042) (lf 999877188910546958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 1044956074325377112) (lf 3293449) (lf 3293449))) (node (node (lf 14563877013) (lf 117659824472116) (lf 14563877013) (lf 14563877013)) (node (lf 1564849) (lf 124809335013408) (lf 1564849) (lf 1564849)) (node (lf 15101304993) (lf 693636810013884438) (lf 15101304993) (lf 15101304993)) (lf 3359067)) (node (node (lf 2617548835) (lf 12482936890) (lf 2617548835) (lf 2617548835)) (node (lf 6107521035) (lf 999917871176597592) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 7010510430214329516058) (lf 1941707) (lf 1941707)) (lf 117653515911175))) (node (node (node (lf 581639) (lf 1144008871808188460) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 123159932829786) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 5903633721598635327502) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 120957419618342) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456909) (lf 13690830894) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136309) (lf 1022399588717477908) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218701) (lf 8559982885914686996500) (lf 139103322218701) (lf 139103322218701)) (lf 3457325)) (node (node (lf 119859250946194) (lf 1026919679140855860) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042021443) (lf 1022424878693253158) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 7674566193072293806102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457381)) (node (node (lf 99517413531813) (lf 12483231802) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849541) (lf 6051198665889813790732) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 990910675612794906) (lf 7315497005) (lf 7315497005)) (lf 102263507337270))) (node (node (node (lf 1646725) (lf 9371783753541599313964) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 7010456380421731205134) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436586065756220) (lf 120958627577912) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5704425491) (lf 1135026961187029038) (lf 5704425491) (lf 5704425491)) (node (lf 1126004372998078634) (lf 1022405086409916438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604055) (lf 747678906030800916) (lf 8523604055) (lf 8523604055)) (lf 3277113)) (node (node (lf 1279055281267048460) (lf 13690830902) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 98531217821732469624815622) (lf 1022439173552586808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 855766396733718550) (lf 135805324288199) (lf 135805324288199)) (lf 3424633)) (node (node (lf 126455112851590) (lf 126457528238156) (lf 126455112851590) (lf 126455112851590)) (node (lf 14027382927) (lf 8191029985643268849676) (lf 14027382927) (lf 14027382927)) (node (lf 958515) (lf 990888685782564896) (lf 958515) (lf 958515)) (lf 1089620))) (node (node (node (lf 11476885643) (lf 9371954890327439704108) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 1022401787203895308) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769417) (lf 990879888481452046) (lf 66526963769417) (lf 66526963769417)) (node (lf 9408965512754617893054) (lf 7674728344649111994430) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1677910037) (lf 1144013269854765108) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 124804905009178) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 972858889278554132) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 6375563279) (lf 15033172022) (lf 6375563279) (lf 6375563279)) (node (lf 5973352521) (lf 1044959920871243838) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 1044956069896192022) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473791)) (node (node (lf 15637749927) (lf 119854821228628) (lf 15637749927) (lf 15637749927)) (node (lf 12396644407632368042000) (lf 6789140486433576091660) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1728691) (lf 990906277968871456) (lf 1728691) (lf 1728691)) (lf 117656804851798)))) (node (node (node (node (lf 106501) (lf 16912523388) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 9371927891819419615318) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369477) (lf 990899679556829196) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 990896382632509476) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957263) (lf 8053506094) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796967) (lf 1022407284896333838) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 8191210130727875624974) (lf 121510733439131) (lf 121510733439131)) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 8412697181293080428596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515681) (lf 1022413883442593828) (lf 1515681) (lf 1515681)) (node (lf 15101206689) (lf 7674539171474529533974) (lf 15101206689) (lf 15101206689)) (lf 3490139)) (node (node (lf 12013838499) (lf 8265105217603160948794) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 124809469722718) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 990888685379911706) (lf 1958091) (lf 1958091)) (lf 126450682675207))) (node (node (node (lf 1630343) (lf 9297969755648862617644) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 126458467762266) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511405016791359471638) (lf 675618013457858574) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496542763149099064) (lf 8560289140584953397286) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14027202705) (lf 126450682986542) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 1022408384810631188) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 720657308266528788) (lf 138553297944780) (lf 138553297944780)) (lf 3244337)) (node (node (lf 2214813709) (lf 12080578612) (lf 2214813709) (lf 2214813709)) (node (lf 97926681079912863791333380) (lf 1044959919260631078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 8560009908611962896406) (lf 128108474179749) (lf 128108474179749)) (lf 3424615)) (node (node (lf 8412490009117514285188) (lf 1026932871938080844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510062301325) (lf 7010429357724455305228) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 6789140497428692369440) (lf 16980484301) (lf 16980484301)) (lf 138546787041287))) (node (node (node (lf 1384601) (lf 94566053740588) (lf 1384601) (lf 1384601)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (node (lf 8191327264458147414166) (lf 7969687072256372719630) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980484317) (lf 8191291218610912624696) (lf 16980484317) (lf 16980484317))) (node (node (lf 83572884127876) (lf 15301640238) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 137998776107030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862875) (lf 6789194534027151147028) (lf 140202833862875) (lf 140202833862875)) (lf 3440955)) (node (node (lf 4228128795) (lf 123151745450038) (lf 4228128795) (lf 4228128795)) (node (lf 15503777987) (lf 124807857881148) (lf 15503777987) (lf 15503777987)) (node (lf 8781695141208057757862) (lf 972859988790181910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3219847)) (node (node (lf 3288670247) (lf 139651667968076) (lf 3288670247) (lf 3288670247)) (node (lf 16040845511) (lf 7969687071156861091852) (lf 16040845511) (lf 16040845511)) (node (lf 111830139851395718072385586) (lf 8191183119025716002848) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 138547525812308))) (node (node (node (lf 5167521805) (lf 138550008840236) (lf 5167521805) (lf 5167521805)) (node (lf 31339638464533) (lf 1022413881831981068) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 7010510423617259749390) (lf 123709622509769) (lf 123709622509769)) (node (lf 17047716064) (lf 8191327250706466537534) (lf 17047716064) (lf 17047716064))) (node (node (lf 2214797333) (lf 9297996781644673400884) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 1022435873004388378) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401054597152) (lf 990896381558767636) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244369)) (node (node (lf 6375858199) (lf 15301640246) (lf 6375858199) (lf 6375858199)) (node (lf 14027399367) (lf 124809335308356) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 6789122479731647971354) (lf 893027) (lf 893027)) (lf 94566925910060)) (node (node (lf 12416589993) (lf 15033172052) (lf 12416589993) (lf 12416589993)) (node (lf 14027432137) (lf 7010510422517748121612) (lf 14027432137) (lf 14027432137)) (node (lf 8121131109) (lf 8560262115688654241824) (lf 8121131109) (lf 8121131109)) (lf 14630469639))))) (node (node (node (node (node (lf 1335429) (lf 123154228772960) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 125352379449428) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 7010591487311040937996) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 6789194542823244169252) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552868493) (lf 12080021550) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025196665124454420) (lf 1022424876948422668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905540248) (lf 7674638246268285353998) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 8560262135479863541828) (lf 3449251) (lf 3449251))) (node (node (lf 5973155865) (lf 1026919677798547508) (lf 5973155865) (lf 5973155865)) (node (lf 8523341871) (lf 1022413883174158368) (lf 8523341871) (lf 8523341871)) (node (lf 123710025113761) (lf 8191327227616722354196) (lf 123710025113761) (lf 123710025113761)) (lf 3490133)) (node (node (lf 1318945) (lf 983094) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 1022439174492110918) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 7674566195271317061658) (lf 909355) (lf 909355)) (lf 94566053412869))) (node (node (node (lf 1220741) (lf 17046757502) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 125358687682646) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623764) (lf 6124985643284297842702) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 828753594928267302) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 1035930175722176558) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680279) (lf 1022424877082640398) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 6789077440436839301140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522847)) (node (node (lf 6107127827) (lf 8486511179185817124916) (lf 6107127827) (lf 6107127827)) (node (lf 5033730115) (lf 1022435873675477028) (lf 5033730115) (lf 5033730115)) (node (lf 1876195) (lf 6125039690877872898070) (lf 1876195) (lf 1876195)) (lf 3408225)) (node (node (lf 55528894341157) (lf 981886981401952314) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504331) (lf 6493893502061884063756) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 120956614311962) (lf 1663147) (lf 1663147)) (lf 139646903238702))) (node (node (node (lf 1187975) (lf 837764094328520748) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 139652607492186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 7969669057857863204878) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 120958090706992) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 981902372551442478) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 1022425976996937748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338139) (lf 8191075026037589147668) (lf 6510338139) (lf 6510338139)) (lf 3424565)) (node (node (lf 2214764557) (lf 963872580610506806) (lf 2214764557) (lf 2214764557)) (node (lf 8412634141899923931268) (lf 1022435874480783408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 7010555464011580047382) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 30239724216359) (lf 117661435084876) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 8559955859918876213260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 7969741125347505913888) (lf 7449927727) (lf 7449927727)) (lf 1144016568860000314))) (node (node (node (lf 9597722763) (lf 963864886311043116) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 17046683768) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 6789122473134578204686) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1044939574134423612) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84023517546404981246148614) (lf 16912449582) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 124809334931478) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114587355) (lf 7231952420594004721684) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 4228128783) (lf 1008923970718318646) (lf 4228128783) (lf 4228128783)) (node (lf 4899528773) (lf 15235514428) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 7969849206241004863510) (lf 66527500755017) (lf 66527500755017)) (lf 3473789)) (node (node (lf 7046766629) (lf 1035945568885194836) (lf 7046766629) (lf 7046766629)) (node (lf 999913480043151502) (lf 6789122472035066576908) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023651) (lf 120957016965152) (lf 2023651) (lf 2023651)) (lf 1026938371845161046)))) (node (node (node (node (lf 1204363) (lf 15301910628) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 16912449620) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 972854491232043020) (lf 6107586627) (lf 6107586627)) (node (lf 16980549861) (lf 7231952429390097743908) (lf 16980549861) (lf 16980549861))) (node (node (lf 918828891648401540) (lf 112155286749230) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 828761849185206420) (lf 124809334849548) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765696389844703002650) (lf 8191183109130111352846) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 999920077514719312) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 1144013269855010868) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 1022425977802244128) (lf 12819308705) (lf 12819308705)) (node (lf 123709890961569) (lf 5903651740395191353366) (lf 123709890961569) (lf 123709890961569)) (lf 3490135)) (node (node (lf 6509830169) (lf 1144052852273938486) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1022439175163199568) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 8560009910810986151962) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 102263507337262))) (node (node (node (lf 122887) (lf 837764092583591980) (lf 122887) (lf 122887)) (node (lf 1062946280693907620) (lf 138552827412566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 7231790287708884205582) (lf 1761367) (lf 1761367)) (node (lf 139654554501334) (lf 855775192826740774) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 11879456911) (lf 1144016568389681198) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 124809334865934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977997) (lf 6789095454835348815892) (lf 123709890977997) (lf 123709890977997)) (lf 3309861)) (node (node (lf 120409073868939) (lf 9371954894725486215220) (lf 120409073868939) (lf 120409073868939)) (node (lf 14161600707) (lf 1022413883576811558) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7010483406417541988374) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 99517413499043) (lf 9298167921729048674362) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124496039062568972) (lf 8190993956846249820172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 7969849208440028119066) (lf 7315693645) (lf 7315693645)) (lf 1026919677798285319))) (node (node (node (lf 1187973) (lf 102266124582956) (lf 1187973) (lf 1187973)) (node (lf 11879686313) (lf 9298194964217533874272) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 5903651735997144842254) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 990910677089189936) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1035947767908483118) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 124809334915092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 7231862348601457147924) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)) (node (node (lf 1279039888104259596) (lf 102262634922038) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1630279) (lf 1022424879901212728) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 7010591492808599076886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3252619)) (node (node (lf 92370185240710) (lf 123158993305676) (lf 92370185240710) (lf 92370185240710)) (node (lf 8707854107422429315212) (lf 675616913946230796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089199) (lf 792721499374354464) (lf 2089199) (lf 2089199)) (lf 123154228576340))) (node (node (node (lf 10403045515) (lf 9371927868729675431980) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 1022395190134030348) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 7305631307199385174030) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783935) (lf 120960775290940) (lf 17114783935) (lf 17114783935))) (node (node (lf 117657945956486) (lf 98961684086836) (lf 117657945956486) (lf 117657945956486)) (node (lf 8389107765) (lf 1022407285701640218) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 855765297222090772) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 4228079639) (lf 14630469686) (lf 4228079639) (lf 4228079639)) (node (lf 5436416069) (lf 972881979761164350) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659657) (lf 990910675344359446) (lf 128108608659657) (lf 128108608659657)) (lf 3383707)) (node (node (lf 11342766245) (lf 1008926169741606996) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770662473870) (lf 7969714092754625363980) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056403) (lf 990896382364074016) (lf 2056403) (lf 2056403)) (lf 14362402902)))) (node (node (node (node (lf 1597587) (lf 1144040758250029158) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 8265123247394833252438) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 7674701295563557027852) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 972867685371576356) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140973581) (lf 123151745204270) (lf 1140973581) (lf 1140973581)) (node (lf 1098977826827436180) (lf 1022399588314824718) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350227) (lf 7674701296663068655630) (lf 122610379350227) (lf 122610379350227)) (lf 3326217)) (node (node (lf 12416458905) (lf 963869284357554228) (lf 12416458905) (lf 12416458905)) (node (lf 1564833) (lf 1022439171941974048) (lf 1564833) (lf 1564833)) (node (lf 15101272273) (lf 7010456384819777716246) (lf 15101272273) (lf 15101272273)) (lf 3391835)) (node (node (lf 3422855203) (lf 102262635135034) (lf 3422855203) (lf 3422855203)) (node (lf 1679563) (lf 1022439175700070488) (lf 1679563) (lf 1679563)) (node (lf 1941675) (lf 6789194537325686030362) (lf 1941675) (lf 1941675)) (lf 123154362794030))) (node (node (node (lf 1171591) (lf 6862999537914772619308) (lf 1171591) (lf 1171591)) (node (lf 1062946280693858444) (lf 1008926171352268890) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 6124994650483552600078) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164280) (lf 990896382766727206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14026940557) (lf 117653516222510) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136297) (lf 1022401787740766228) (lf 66524279136297) (lf 66524279136297)) (node (lf 123160135155916) (lf 6051252713483388846100) (lf 123160135155916) (lf 123160135155916)) (lf 3522861)) (node (node (lf 119859250946186) (lf 9371972909123995729972) (lf 119859250946186) (lf 119859250946186)) (node (lf 55531042054213) (lf 1022425978204897318) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 7969714098252183502870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533)) (node (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (node (lf 121509793849485) (lf 6493920523659648335884) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 8191327230915257237530) (lf 16980484325) (lf 16980484325)) (lf 117656670355510))) (node (node (node (lf 1253521) (lf 112161729380396) (lf 1253521) (lf 1253521)) (node (lf 3691421747) (lf 9372081019704308629600) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 7231817309306648477710) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065690684) (lf 999900278654730296) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5704458261) (lf 15033172014) (lf 5704458261) (lf 5704458261)) (node (lf 1126004372998078618) (lf 1022408384944848918) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913288357932669026390) (lf 7010510426915794632724) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3309881)) (node (node (lf 1279055281669701644) (lf 1135019264605519926) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12027736550504451858438) (lf 1044959920468590648) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108608413863) (lf 882787994900594710) (lf 128108608413863) (lf 128108608413863)) (lf 3449251)) (node (node (lf 126455045701766) (lf 9298194953222417596492) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040845521) (lf 5903651734897633214476) (lf 16040845521) (lf 16040845521)) (node (lf 974931) (lf 8560081971703559094304) (lf 974931) (lf 974931)) (lf 688135))) (node (node (node (lf 13624369291) (lf 125355869110316) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579221) (lf 1022405085738827788) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769369) (lf 8191075022739054264334) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089213) (lf 990906279982137406) (lf 2089213) (lf 2089213))) (node (node (lf 2214797335) (lf 8264979113515059462196) (lf 2214797335) (lf 2214797335)) (node (lf 4228341815) (lf 1022424877887946778) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315920) (lf 120956211658772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440973)) (node (node (lf 6375858203) (lf 123153356161078) (lf 6375858203) (lf 6375858203)) (node (lf 7047094345) (lf 1022425980218163268) (lf 7047094345) (lf 7047094345)) (node (lf 128108541313192) (lf 8560289131788860375062) (lf 128108541313192) (lf 128108541313192)) (lf 3506559)) (node (node (lf 11879653541) (lf 1135026961187029076) (lf 11879653541) (lf 11879653541)) (node (lf 1513254010118275088) (lf 738667308729532428) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9224480056518695862450) (lf 8560226086891635212320) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144031962157006934)))) (node (node (node (node (lf 172037) (lf 16912539772) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 8412724221582542372950) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734814781461) (lf 8560172032700990390284) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 6789194543922755797030) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 138546787041326) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796951) (lf 1022408384407977998) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733373595) (lf 8191327224318187470862) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 1022418281489170468) (lf 1450145) (lf 1450145)) (node (lf 8302034753247350751392) (lf 7969687076654419230742) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3539291)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (node (lf 1663171) (lf 127558584336488) (lf 1663171) (lf 1663171)) (node (lf 1958059) (lf 828746997858500634) (lf 1958059) (lf 1958059)) (lf 376837))) (node (node (node (lf 204817) (lf 9371756731943835041836) (lf 204817) (lf 204817)) (node (lf 34637770711055) (lf 1035947769116541018) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215052822) (lf 7010438366023221690382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024123) (lf 828759092486406192) (lf 1024123) (lf 1024123))) (node (node (lf 1543675923) (lf 688174) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 1022413882368851988) (lf 12416622745) (lf 12416622745)) (node (lf 138553499295948) (lf 7010483405318030360596) (lf 138553499295948) (lf 138553499295948)) (lf 3309873)) (node (node (lf 4093911067) (lf 138550545711156) (lf 4093911067) (lf 4093911067)) (node (lf 97926681115941660810297348) (lf 124806381404208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 747680005542428694) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 1035940071327039564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323533) (lf 7231790286609372577804) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 738678303845810208) (lf 16980484269) (lf 16980484269)) (lf 139647037456438))) (node (node (node (lf 1646745) (lf 8043744281021662281772) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 15436021862) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 990876589946519566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703836) (lf 8191327247407931654200) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98966046916740) (lf 1144039658134208558) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064504365) (lf 1022424877619511318) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321431) (lf 792714902304587796) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 6375612443) (lf 688182) (lf 6375612443) (lf 6375612443)) (node (lf 127008023044291) (lf 124808529051708) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 120956345876502) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375485)) (node (node (lf 3825541159) (lf 1144026463994839116) (lf 3825541159) (lf 3825541159)) (node (lf 14966907023) (lf 990876589812301836) (lf 14966907023) (lf 14966907023)) (node (lf 2023669) (lf 8560118000500578123808) (lf 2023669) (lf 2023669)) (lf 981902375437156438))) (node (node (node (lf 5167751181) (lf 139649520484396) (lf 5167751181) (lf 5167751181)) (node (lf 33538661720085) (lf 1022418279878557708) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509721) (lf 7305658328797149446158) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 999920076306759742) (lf 3162371) (lf 3162371))) (node (node (lf 3825410069) (lf 9371783757939645825076) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 124809334964250) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 8191210134026410508308) (lf 15101321437) (lf 15101321437)) (lf 3342673)) (node (node (lf 6375858191) (lf 1144039658134208566) (lf 6375858191) (lf 6375858191)) (node (lf 14564270279) (lf 1022439174357893188) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 720660606801412122) (lf 893003) (lf 893003)) (lf 918828890909671468)) (node (node (lf 15637815465) (lf 123153356161108) (lf 15637815465) (lf 15637815465)) (node (lf 15101206733) (lf 792710504258076684) (lf 15101206733) (lf 15101206733)) (node (lf 8121131093) (lf 999920074293493792) (lf 8121131093) (lf 8121131093)) (lf 1035951068658057312))))))
set_option maxRecDepth 524288 in
private def p23697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192c2554ec189663b02046c0250119022e012808a866314ac19840df804e037a06ec02701b9036e01380da8ac314a42b046f7804e1bda076c03901d903c601c80f081df00e40774093806e024a047c025011d03ae01c80ea81c3009c07045418a4e15022a1c5270a85157e294855e8abb14a42ae455b8a52156a2acc5290ab106ee01481ba838700a40e141bf805206fa0e0c02903810d1e0158346868b00ac1a2434b80560d2a1a4c02b06910d36015834c85ab193416a42d78c9a0b5a16cc64d05b10b6e32682da8bb318fc2ec45458a4e151232fc6470cbd26a631f89a8949318fc5244d31805234c20e8c03b03a13db62d889548cff19fc0004073812601c403985a89ed7126c09a432f86c614ac19785f6882b105420b801a8a9717142a549a98c8619144d44a498c8619045244d838b8e187c33548e38b9217144714d31809600340df4c6d98da34c40b68d829ed3362c69c816d18e93d9e004800b02653d9674d872e9ec7148c2e386250396152a7b0c6030b5a194e31f86528d9f03943ab86cf055d1ad63a286b49ebf050457646558c7e1952756c2071d593d7620684cf091d3d6e267866297d32f6c5f481411afd2f6e09d814717b53d66322820705ea0b1a7abc6b90dbd3d560ed8b3c8e6b1d1439a4f538b8a1522348c74f0d2201121fdc3fb1e8f3d1c0224f518e661d5c3b2469b8eb61a6a3a4c7630e9217727a7c7570d9d1d2e3ab874b0bb91b163b186c49e9b02ec0314f4b8666108a7a4c701084d1b3675886cc9e8f1a443a786fc8d5b1d3c3564f458162018a09bc11b00c504d609b800f0269194674e86050afe194277bc3a11ded0e76137826d07393b4e32282f90e2d1c5676987149e6b189c79a470d8eae1c327a1c6e70dc51cfe3a2873e9dff191417c8efe9e83191412f82f7058d3cfe39384f89e7b3b643af4f3b8c8a04ac26384909e733c2c2d44f378c3e17143314f3581ca0ac2786c68b1e193cce1cb83c69d33193474b82db1d3209b41378f18894f129c0224e978c9a169c10782111d2d1b4e3a786d28daf1c8c36b4741881a10ea2c7c7410b1d3c5e32685f504da09bc78b84ac8ec3106400d46858d0a1d82798c76f0e293c363218491091e16147864ecf8c9a04bc1d38ecf1e5d19a632086689e5f1934108812f05b53b1602d805f03251db618b8e7e8e57193476247178c46199a345c63f0eda1dc434586850ebe1c5c79746898d121caa349c0450d260aea797c491091e15fc2e986509e5b03240784d418cc219f2242c46908751206240805f090919960e58d4088c71934184867488bb118c2f4845c874717243208623060619921cfc3a3073e006a795c6410ca23ca66fe8f278c82187c2e286649e4b07fc2ba454f8a46153a791c5290b9a0d8431685609e430e5c7844f1f83ea07bc2a041d18a5214b40e84f1d80fe306a38ec6890e393c6e3b187169e330e9c78bc3a500350e761ce839900353c563318ed19da21c5a789c01702653c462df822e9e1f1cf43b94f0d8bae198a785c52b0a5a006a37cc7450df13c262e08eec9e0f19043324f058a4e183c2db85409e07149c2dd8eec9bfb37f43b6473d8eae1cf22cdc59f0b360b52780c58f0e361d143a04eff84be0b1a77ec20704be0b3a77dc10f01d53be631f86509def104c25246638c82198a77ac7151bfb1dbc3af46b98e8a1ae20e7c03b039d1a4e36a84a78e861a4a14cc02903de06640df428f851e179414c40c78826129a062c0c7018a17da6fbc26705a911262f585f508b5110e22184490bed375e6fb8dcd03da375a6fbc1e903d6377a6f9cdf71bfa0ddc6f94df786f20dd46fb4ef3833206f209cceed0b52192c09c4ef183e207bc1174eef83d6079c6e682271b793bb6326820b0b513bae2e68ee9872e16a2773c0c301b53b960f482b89dc7030c08980da9dc300f41c080629dbf030c14580da9dbb022404586ef8b8208ba36dc38b0aed022601280888d571d7435546d983de00ec0cc81d28d471d6c3774185859e061436d87630d45196631f86d90dc21a2c344875f0e3a123c24885d30afe1962343c1a705d61a1a76dc6410c460c143354eb79d6e19643af868b0db21d1c163858b0bb93ade2be85810bba0b1c3a587570db91bde06080de8d67192c26d8eb68d0f0ce4304807f0a4214dc39986870d661bdc757858d075d3b663b786d89daf190412f8623059e3acc3324ed59d7a13da769c76f0e493b4634287709d9f17d425645738ae612b2766c35b00353b2e326820b05b13abe2da8eae9d9316fc1194ec784ce0a5a29fc5270a7d3b1616b82d90bca165c32f4ec38c960e6c2554ea18c963a82760c6470b7a0e6c32f85e309553afe09582ce9d7b3a6c3924ea59d4a297a75dc0e503013ae6325841309c63ade1d084a49d6b192c20984e3074212b22ecc6070b660bb432945d18c821764345875f0caa17442ea866705923ace3b88eb18ec61b6a2ecc6410db21db416485d90ccd3abe03f82209d5b09641634ea594c63ab45318617099a1904333876d0d161c9453184cd1d493ab618289809d570e1c2bb4ea9845e0c341484ea78c821c5438b868b0d0a1d7c3b886510af6198a752ca0908de3a8e0c684f89d430e8420984ac9d3f17ec2d886529d3b190c205848c9d371dbc3b64e99895617d416d4e97895615ce20c841b003515c62b880610ae5) (q (ReplayFast.packedGroup 6 0x25d277bc05b068d3afe13b867b04ee257c4ba8677130e262c2378ea30c2e3eea4c0c6890eb1255602b84048c9f0484164435984ce0a4a13bc9890c9e09dc2f18fad06b239fc4af85e31dba255430285b11df21d7c74d85df0a1a260433c898b09aa25a422d83611f71260628885e31dba255430285b11df21d7c74d87650e1a19e44c589871e6e260430b86630b860e841f2834f06c23e544b443599f5a09dc2f1864f06b239fe1d084a497370c5433a427792be26243278fad1d7e3f4c33c898b04ee13547b642778c9e19e44c58ef70c0a18fc3278b9b12d21024310898708d63a4c28d8dff1fb2199c73f877306221bac13b874b084e23c412a80d305253f660ae81631b723cb46b94fd79ae2058464f4fd5821603aa7e9cebf1f5a193c4ba8fd312be261c2378e931dee12027e9c4cb1edb3bdc4b44ebf9f5a26244af860506b214447b687650ebe1c3474d864b0c9e19e44c3898b1fa613544b48ebf1f7326047dc8f269fa7185c325864f1e6e198c4c085c307423afc1f28969069e3e562048f9486b319f41ac8fac9f8306e42dd854486b3257c4ba898708de2624302864f097e06341cd8fc10caa1da434484f909fa132c1f889691d4218ac2e7867507d60f9418b83591f1e37947e8c05709113f0617482f105de253442188f11f670c247df4fad92be26244b78fb31f5a2624205860512ea131c327818d024637fc247871d062e1da47e08fc58afe3be27d9c4b91312257c4b78fad881619e44c3898b0c2e134c7d6464f9f66136c4ba8fb30c9e261c4c5861709820634271896908da13e47ddc7251d363eea327cfc50c9e3ecc273867c9f9f082c16a4fcd84ce17da13bc6eb0dfe1d2c21382770c713f2e1bb81ed1e8f3d1c1fb4fb392de3ecc33c898b130e130426f8969081a3a9c33d89889d4f185c2fd8ea69f6713044b78fb312bd3f262d686031df13ece4ba840b1f66261a7e3c64f0cf93f1633b89889f87102c7d94fc18246124438e87690caa0bbc17482f111e225344218fbf841637da7dec06b01113eee3338fb9860e226a7dbc40b1f593b761cd8edc9f6b0d841f24fb388de1c5275fc62d1d7d1c9e39384f89d7f0e84294841306c23afc22d4fa7865a0d12753cea7091a15fc2c28fa69f5b18143288ea7091a1dc47d64f0d9d4e048c7864fb188da13e2393c7270e4a1a1474d8ef90af6198a7d7ce9b091a3eb62c286629f57158c1a785589f531c742474fa78cc61dc43428ef89f3f15642af85911e3e3e7c0e74fa58ac63e8e23386349f4337f43294f9f833215027a9c6531e7a0b22383c1211ea5177638385dc9f3b1a5c19e4f9b83ea073a23ec05f1d420d6423e8eb708b93e6617786529f2f18147b74f9588d610e27c9c07307d13e4638487509ee716dc7b94f8f80de024a7c6c6850ea53e2e08680ea9f1317f42b286369f0f08042bb4f3f8ca23cfa7c2c5fb08de19443a986389f071c3438c4f818d1e1afc1254f7f8aca3a762d78e9c9efb06e41484f7b9dea194a7bcc5b30ca53dde0f681df0a951c560c681230e29194678d86850ca13dd6073869b0d053dce307853e9edb12bc7b68ef89ee30ffc1cb83e48e2b123c38a84f89edf16c477c4f53840e3d4a7aec3a1096212927a9c2e90ca63bf679e82ca9ddf02ec0c94edf881a0e442464edd895e129276bc251049e018a75fc413095a17dc23280cf1df53ade06480ea9d5b17fc23786349d3f1a3c35f824c882f117422d841701d53a7619c85329b07081c1674bdb83fe15da1f3c59d07cd1dbe19483628ec711ac31a475d87223a720c2c64503091d6e31f8eb680e700dc03946518c7e19422b9c64b0ae51d5e0128edc8eab07b4777474f8c8a3afa3a6c2f91dad152e291854a8e8f19046c1474582922f6a3a1c6451d591ce62918f528e6719047ae473184163bc2396c2f51df91c5e32087168e47044c76f454d8a461532165c645059514ce29085328a93148c2a441ab804206aa0d4c02103510cf6011833c8677008c19d433f80460cfa040c01d0101039e01880e6839b00cc0e641ad804206b21a9c03506a50d5601a835486a300d41a84357806a0d5a333c6410ccd1a7e3b1869e8e071d8c381470f8ec61cc234ac76f0d291c263b787388de71dbc38446cb8ede1b2a000c74300011a063a786808dcf1d3c37946c98dce1b2235bc6e70d6d1a9e37386a68e0f1cb438747058e5a1c1a352c72d0d491a8639686a08b1f1d142c746ff8eae1d52363c7570d8d1bae3ab87048dcb1d5c39946c18dca1bfa35fc7230d7d1ac639186b08d5f1c8c35746978eba1baa33fc75b0cfd17763a685dc8d2b1d1c2ee42658d820992022c69700891a3e34a80448d1b1a3c02246838d1a0112000c68300011a0634080008dc71b8c37387790cd50b1e32282c6859f191416742c98c8a0b22166c6450599195e31f86568d0f18fc74f466b8c8219aa248c643092112563218494891b190c246448f8c86123a249c643092514d629085348a6f148429b45b58b6a1a1a77dc0391df53bde3258ef683df07bc0e74f1f8a4e3c7a788c20b1e213cb601c8f2c818f192c0634df78c9a37da779c1ef1de53b8e0138ee29dcf009c77346db84021b6a0e9c03b03a5075e01d81d686c700f41b146758c9219d20eac03b03a906f601481bc8953192c25442dd8c9a0b72256c64b0959129632584a48957) (ReplayFast.packedGroup 6 0x2c24581827d15712ba65c38b97086a2ba287fc0c300d23c2a87ec60f0cbd3fee3098ffa933b133c262899c9337266c26489a2a1f71a3c36b8ee4a1e70a6487990f98b7614fa87bc329069143d60f981d2a1e706640dd50f1816a0222710c23f1c4143be136820f05a943b608880da9f3715847cd85589b2315140fd853e999b36445fb8141199943ae2dc83430a8943a62e08234a1cf04bc7fc50e588de185c75ecebd09f1438e0568f8e8ec3169c1078761094943861cd84af09513c5e2fa8f16a1bf169c10782110ae542b685687509e7f11bc79f50dd8ea218e274bc5f5092e128474b82dca1b7186c2368ef91f1a18d286cc3612092432c23285611df607d400a81cea1af139433a50d5821a03ba869c7090ebd434631584e508c7173c2314f17895a0e9c78b50cf8826116a866c1af2161432e1b0862d08b53d6e3108f5aa19301a416c4eeb8a523baa863cf430ef23c1a862c4d91db9430e3628752a1833c1c2c382c6a17f3e9c1a2832908b542f612b8694a17708bc11a8251011542e61ff8f329d770c1475d50b78bd60a4285ac4d908b542c613390b0a1671a940c050b19d8e0a4408980dca15f1c3c3a950ad9d36198a855c60705c6194a75ecebd0cc53fee2dd8ffaa153181477c50a79d4a2932787c40501620fba074c015001e03a478740cd819a032c2fb43d180ce02ac04943c98b2216741e543c587a216541e443b7878a0edc2d450a584da083c16d46ed82220372357c6af0dd93ba637e83f48f530d241a285b91dd111362aa844d06c51e46309854487db034c13e8421052a241a1f3c3e707d91afe2e5867484931a3c35f82488f1b1ea43c882f90f19219e05e840490bb0ef4202485990ba11bc236885890bb21742348866a147032477d50a18b2a169c117509f857a0c8284ec5bf077f184432f43b387660efc2d4509b820202fc21a80e6a133033c2fb5097833a06fa84ac0c301b9424e2ab85769bc332fc0a68de0a12301a4045508f80ea04ca0e6c2a5032a073229dc53b06913ace7838eb3058d42360fb81be873f0e7c839508b83f206f2844c53d0699182e304860b0bfa242a843c57b1e0d374604d80991ba1333e053809d18c90fe600f80230042333a1f9c3f300860fe2842c3751721393e357868e9bab3754726ce4f09ea3932787c41508bd1ce630f8f271e1e1ce23b7c37b0edd06a60ca81a8a0c7089c0de50538cb6183c1a483c690c716b42d98862a01319a475e84fa838b071480484ff20a629544fe8a5104ee185c82287730e1a41842718a20a0a7418c13b90450eee1a240c684f920a2138c8295063831a2844533827708de13e4394870d09c6418a841c30504ed420617885b30cad37f66fe8ff0a0ff0454070507d8bca0b6a83dc26f05b5103e3af8e9b081d41e60e58a4ca0ef02cc0475075821603ba839c5cd0b51071613b81c509fe28d40c69009148e41143bb868909f2290c23789f2a0e301a4099506f83463aba836c6cb0d85402633b9008a0d705b4635506981b20a0a804c4e72011419e34484f88de711a43798484a0cb17ec32a506394aa28447ef8a30a0bf0bc482f50618812401a82fc6051ef1417623484f8a0b716bc81643af87220eba82cc6170ccd415e39484f8a0ab4144829c9e908de28b2828c46d08d22832827c0c901d91bce27c86f30e49413612b82aea097068c1998544a077185c8114fc38c4609da0e2d03b038911de248871d0eee103a208c05701b9103e8228276838b13fc7e1904b209a122c25b90330752185c33187730eee3d3c352868904ee0c1480885db0816104420787d70fa627f4091818d092213e427d8183072a11dc23a809d038941362c285c9091a102c45f504ba06228427e1c71d0eee3f0c13b50498b9a18b41b085589f87411452a8a111f86299a823c38d0af141161828716a087095c3a550418b1a0b3a81fc3070ccd40f6183903c8e870b8c3a1503d8b9219a281dc48b0cee402281cc6190e9540de09582cc8d0316c434050358b5a16cc43b5033941a40c6091902f8816123a816c3390a6d40ae0dc8296a053072c79a50278d7a1b4c15d50258b62408a7bec6131ef9408e77c8dfd0ccd408631685f6a03f0ffc1cb8fb58b9a3ed280ec6130a7d406e2c4848ca033173c33a501780ce006a80ac5b31df1404e312861d14bd4046091848ea01f181c3028908a01b17244704f998c0e3e62754c6551df23fc417885ab0b5a247c4368a3b04ce082c30981b91d520b52805c6230c3a299a804c4ff0971401e072900588d610ea7eec25f1fb9400e2358422a003189c30e8a2c9fff167c6fb4ffd84ce0b6a7fdc1b90a811a062d9885687ef148c312874a856f099c16b41c587ee1bf43488681056e0714156468b82461a2c3334ff984220b627fbc2f704be04ac167858d1e753fd63448ea29fe70ba41644ff185de181c32a4fef81ca359a7f6c0f11e5a032c16b4feb8bf618145064fe98d2a1d7a7f3c1d51fcb01847f1c05d09113e1630e8f849fc3177421d4fdf81ca189c242c40909093f7612b88f89fb703943a04fd98b4e08ca7e9c0e50c4e1d027ddcfbb127e0b844db4fbb85de0ba447c4fb983e607527d6c05900ba064a7cacf9505de0bac43e4f95927e0bc441d4f6d839638ba75fc11703260164160427784ee3db475f4f39825e04b41698f389edb19dc33d898b099a))) (q (ReplayFast.packedGroup 6 0xc474f475580be1abe00780dc8577129c31986d505751aa606a914700be452c05e85bf0bc2197c2f9863115ea04f4540822705220382318c41f228e17cc293852b0bc2052c09f8a751602089c145829115de2bdc83f82790a622bf43198934883f2d3409f8af2835b06b40f48b3f027e2bc2193cb5d027e2be20d6c103064e04fc59f81ad16b50c9e0818af115ee06b6011911c81ab149c2948dd71fc63c9405e85bf0bc21e3432f850d1fc6168c2f98dd722b20a4c8468235016a0c7c5848ab901fe2e1c581852b0a4e2ce45868a6d0a52085458c8755228244ac8a88373023e18c429883a9096606b44988907123a1abc24084890d52035420f8327085e043c34d849315aa039c38c829f07ed4236293852d21193f8e29385bf0bc2197c3c6850d1bae45642f980bd0526168c296822f1fc606fa8acc1150911375e29385bf0bc21e3405e85a30be614b402d805f00c2375c8ac8233045e022c0df800f22bf0374149515980c2017c02d85270a5a0c7c585915120c6279453b80dd018645560a28aeca2a32c2c2d185f30bc208d4148909120fe44fe89f8aec9baf1e341c4837f071a0d94030852b0a4e16fc2f08b39017a16842d185f30a5a0ea41e58dd7052606fc117831f161a2c3c5c38b03064a2c64357c2150eaa14c40d686af0679375e29585270b7e178432f878d167216841c483cb0a1a0dfc1c6836500c2017c02d80bd0be614b410a907f22ae0a448318dd703262c226ebd11f1bae064c19050fb8152026c5554dd7862e2c345838dd716222b5401180a922a12ce61c283488f1b14ac29385bf0bc2197c3c6834900c202f459985290a5a074c59c831f16112ce62df85e10cbe02f43c68b330b4617cc293852d167208d487d81f7222b0a4c0df50fb8a4e14ac8ab8349070e0c7c8aa8b130c662c6259cc5bf0bc2197c3c685270a560a2a599c5a30a4e14ac14582328f1b19ec33b9115063e0c5c2f985a305aa16fc11782330a4e02f42f0865f0a5a08548af8293037e0a6403081d9229e1e3459c8b33169a2d3c560842116e30b844ca4b33a29214a42938571020e2ccc0198b7115922b4455f837701523a7a5b8c5290a4e15c413d8b6b16b618cc2108a0c96732d445b1827b15951e368a485290a4e15c43c68b5117162e645658b39168e2dc41bb80a901fe00cc15090fa8f1b45243c68b4f15821084484478d8a52149c2b8810722a62e045a58b75167a2e441b882390f1a0a848ac515f8b7e168c119915d8166456e0888192a2b302a487d515181f23a7a88ac5290a4e15c405e852d16122c4c5868b190c6644ac5069115157245448ab81d322a9455e08480c101b945565828b0915aa0a944c351538c6624f2477c2a511dd2b0e8a98ac304f22aea8a9c27b04fa2c82599cb3304f62af2895cb0b161217cc29385e116060a4413c912aa2a301740da80e0a29f144442e514d96be13d45b140bd817a452e29485270ae1393e1de808a9637079c0f08b1a9257393c0d6492786ee0dcc5bc49258a4e14a449589250aca249a8a3d147029204fc55b5147958604ec57a40bd863a02f2894c09f014e2a2a4f2cb0b14ee053455c40bd8b7e168c05e831b045d0a2e1e1834a831f27944f540bd817a16fc2f0865f0b321684894828b031e14448a383bd016e2174848808b00be003c03383ef096e138c07683112282452c55281491529452e0ad816102ce345a8a4c01f00462b128a3c5a3063608ca0c7c31b031d443e4098a81028e2b0a409c149221d063e894828b03f202f4294852d042a19ec0e98529031e2c645878b050a8e19dc853418f965e14a489d91430066451c5638ad1157e151c1b48813149a063c88e51478066029c00f80fd10020ddc0a48e9f167d451600480470115200e2cc85a107c902f62df85e10cbe168c05e8803063608bc881c28b2251279e5c884f5173102f601e85a30a5214ac288837d06c6217411a8233005207e405e910313ce018a8a1cb3302922af28a0caed161644fe0a18ab8900716fc2d185290a5a200c888cef103a5200e18d8802a21f052c53848038b7e178432f85a3042a08cc89c84ff07be44445978df3100644f45898ab916222c1c5828a9b0202007c0548033221d44f6899913b09ea05245b14df39be644ec1bb83751731200e4018b2f227a2c4c55c8b11160e2c1454d8101003e02a4887513da27a44ea597cb2f1696077459e4b2f83d60784597513d814e093400f80fd07f520060a48b6a849b029c565824d020a200c35e88010d2144461bf9110849b029c1268abea2772d7c0a48ac8a27316642d083d107d544de0338092a26b44d45898b1709de2c4289ad135171613c45c7513589ea13cc5cb5133959613d4564513182360dfc2444ab5958e10d455a49bf822203824dec9c3137e15944de512f8186037a896cee7009243fa895c531126944a6293852d2201449e52691258aca292a891c00f011544862988b0ca23f00d40188ae0a23b029474f49e7821a446a4f2c5270a52279c2b289e4a237179c2f8846107a6117a88ccb15171a13d45c951178b1a124a88acb0d08422c4a889c5270a560d22888c5290a56111c1b1510f84760922886c3b907060d1a885c2a515a943fe01390fea213044c0705107870602dc1dd8404a20b2a3c0a38ace90bb02dc42e51038236018c0fe81f9046144060fc81be970f) (q (ReplayFast.packedGroup 6 0xcbe01e832ea0c3188c863501d8c2640724cec05721291a9e26a86a6933726744cd40e980a203a2366c62720c10d4e01c86cc8103028404041db86e60d4a06ac1db01a9071626081c4a2e713348224f898c323e2223ec4db08f914f60fd853c851307e41444b338a062cca0d4c1db03511aa62c986a8a0c707dc8314dd1813a3742667c0a9199d3dde30f8f769ebb136c7ae454b8c3e152a396c6450e591c8e01387229637019c58d50f7822242521bdc37b21ed0e161c291128d7f18a435f4fc18c263f02779c0291de5431e17c90c71dfd43a60b08165191d42261359174a03b06e47e083c321d1124609284909e9b15ec2c08eb29de30e3424441fd931226dc17a88e6826f07f409b4dd783ee06ea6acc1ff0af10a3608980e1051a37ca6abc0b7011d1a4601880fb0d212f3e0dd901d03792bbe2ca83ea95bb0e1c844453d8a7a06fa0dac0dd01c2003c77881b501112b6e05a916a8a7702bc7c743c18b3e169c1f74237846e355c1b88d5d06de356c28b83c0889b05a461e43c18782345411b8d5706e235741b78d5b089a04646968aef179e0f846af444d846e355c1b88d5d06ca12221f0c0b7077a42421e0c2371aae0d9c6ac836f0782356a11bc2371ab20da46ad836b1aba145c1f044458b22167c11743e1846e35641b68d6306d2356c1b58d5d06ca0f846af8fd11bad0f8611b8d5906d23d346ad43c187a60f546b08175187901d603b80750b510ed605d8404846f45cc7f1832906ca356c1ba8d5d06ee358c29d802b1abe0ed41e082370a1a120211bc3751aba0d941bb8d63089a2b7456d8445088e17dc6b082371a5a05a461e83e12132057c68a43e1807a0f842d481a100e2006a8bac269003545ce7f18f4d8772357a0f7c19903dd2bbe09e81471a2a32a46af81ab1aba0dc41b583751aae35646ad832915dd15ce2b9812d00351b360858f4c858f097c15886cd058d3f363268fcca2e33e6412b8fe8a1fb16dc87e516f9bee184475dc5970cbd1de618b90188d4f3aec35387791db50f161e283c6a2db02cc8b5c069011145a6103874c878b170404483c4a2cf129c389847a8edf0f9c3b78fe3072e17341f55165868a3f8c19583e4a2c718cc13e8916970f2e1c1b1509981a242628b0c2250b5145461d9808aa24b44948534e4f816e393a11bc50f02321222116c22d0b2e08da8a4c05705811a6e34d80e6a287003c0445141893612e289ec32506a144ee1c38348a2570e041b150f9837643e40df511d8786022a88ac0b30115424e05980889fc70ca41bd83449eab18ac27490189e4b019c055808a8357030c0d54ef1800a002c0314ee9800600240314df3818a03726ebc38b0a221012144c289037d2ec61008574970f17342ad4b5d80d601b42d44b338712043c225848286a70c942a38352963702ac044433b86ce0c941a8833b0d2e1bc2196c32d0695020610c808095f3017402f90928c63077c3184af58a02064a36bc68f0dae0ae2579c019037d06ae08a80dc832b076c0ca81aa95e308040fc854095df0e0c1dc83448e8b1d145d8813f17752b4e308860f037d12d625a814b027e29d2561c70f0e7529b6493813f229924c65cc84f1174124ae0378f0a924f2bf427a8afa924b2dac09f8b008d53168c354490795862c7c5a6827f15811e3604c8aaa8d5308d484682328c630a8415c441f8a4e24ca126c92717020dbc5c841ad96363d5459640d584fe06a205ec0bd01aa452c354824d0c6214ac2938349042a451c20f91570f1a04fc5b58b5b035a2b6a3c6cb0115ee2b4c0d6c373006206b2318c78d0be609342df85e10cbe452c06a80bd044e0a448a386310dee2bd40ac8ada8f1b09348a580d5017a16fc2f0865f0b4608cc31884b595ea04f4540424d8b4616fc3c6824d046a07dc119424d8b7e168c3c68ef103b2017402c804b0a56149c2f0865f0d520d248a580d5030e085484890ff075212d41de91490912241c0fb913b228637cc89e80a70066093407e891d8d223ba2483c05d0096168c3d78ed7045d1e362df85e10cbe02f43c68047120e42442598f66920f012400585bf0bc2168c2f985270a5a08d48af81be8f1b149c2df85e1017a168c2f9852d0eaa1e3402b80b5046a06fc84a82928f1b16fc05e87550bc2197c354914b01aa168c3d78063120e424425a82270be6178414890ff0f1a2d34561891c8f1b42441de90ff02921e345688377159124765b5818d1249241e07985bf017a14ac29385e10d520d248a580d50b461ebc2f9852d046a06fc13982930186042408a8f0b00de204c3498aa502c22b6a349c14b15262a1c5468a6f06f207b43494813969a052c53f47af8052009411a46a9a296035405e85bf0bc2197c026805500b6017c03083650d521d5410a87af16d62d340f681031026089c034909121fe2c8478583c3077a452456180c916b62d7c56d8531014e00c44954813a12a443a3d7c75502921e3484a88128d27008c319802f01321a4a3c6c5f30a4e178410a8227212243fc1488abb07860ef48a48ad115822b2456281e504f214c408180a70f5e24aa3aac5a30be6149c29685e1046608bc87f91148d530d948a580d5017a16fc2f0865f042a451c20f81030d522ccc3aa813f16022bc457b81ed014a008c8ab878d15a51d56081836500aa01345b58b3f16b607b405280230eaa3c2c0608adb0f1b) (ReplayFast.packedGroup 6 0x1b0a527c7711e364042366c4d50d99268e06c8bbc92f3104c271894b9eb63ad23adc75b129626aa4b3c7650ebe1d2c798901a8443068c110494b92ea0bd446b40c7882612b485180c68eb726ac4a585ff12ce25e44ba8a5305d21d6c51049798826435c272859d095a047c4ba8a5312e7097c90d875f1db23fca4b3c9670bfe268c4bc897b12e63ca47d549a392ce268c52b8a4f1e4e1dc475881210e5a236a851c39b097d25b617492251f55259e322867d0d7e1304272848112ce25e42ee8a2292cf1afc27284c10bfe25b44b38b738eca3eaa4d4c2e90eb5268e2ff825f05d23eac3af8ed90c9d25b624086450bba28824b3c6bf0b9618a4272921d12cd252e4d485ff09722dcc4b689a30816252c30e874b0dba1c643b290a3243626ba851c125059f445c16749a3897228e44d182e91cc525b62ff896d2146252e4bc91d1129525b64d1825f12d942f676991f70ee6160c3a550a384be26aa7c1d12f01be09bc16b46c38d860a0a3a0c0e509a2048c3a08f83091d3dfe2ff8f7e9eb718b41b090cb1da3428c2324b6fa17a1d7a2eec25f08d6102430e85ff05ee401c5b785dc8b170bdc12f812b0b151cce3998ed11eb547de32186630ee647dc3b851df8812477a91ac069222948068f18fe3233a14fc1af85532401475637f86eb0bfe10b48ea8634a4670c1c78345b58b6a24a2918c37b078d47e62de91f8885311ac20485ff0dd61bfc91884289d670bf42e482071d6548c68ea876280eb01d40984f498bfe102423586951e9148be33b8a549e2b17242698f1484eb15947c482750a691ba63a5871909190cf633f86e9067948b62b28762a457167c119522981b21d943758426a44f1d943b99087a10e3be21a1c343066148963af8e9b1db24302911cef90caa16cc17788388a9715942a54fa5a0923e9486552218b8a153a8e8c2e923a13f1678d86851f8a467a90fcefd0ca948762608438a263117c8988464a43726ac7d5c2e90ca910e630d846b08121c3437f84391f561d8a77acef5205d48663b28fc8a32b06ec8c89194a06b40d477c5217811608b28d4c7730e2d0cb68d4832d095948562d786e4a427104c27284aca423455c230520f8052009c14b520d89ce406286bc62b21ad1b9615983390bfe1b94375902d1d3a068c319828f01a610b2905c3610c5a17347cd520986c23e6a903c34f07dd3c5678a875ca40b12dc87e52038b7e21c2900c20d0b51474632a91d10ebd47fe38e875ca15716c485551fd8b8617142d48529214d47ee0e5854ea3f312cc32f51f78e963c6c80d51f58b923c1a8f9c091048547c6768902e9f6f134c7db51ef8c1e15127f7c46b1fdd47b664d8d6902c237ba8f5c3970795273677c8fc90b6227325ebc14d17ad47a61af8f9a8e2b131c38a50bd8c3a42f28f3c5cb0ab147962db8544a3c700ac0148544a3c302b40394f4b8bfe1bac37f863d0c72158c2eb8f4b0a7d1c7e204871ea00b102480250398a4640e28efc46b0ec647768ea84228d931b243b551db84d647662d085f68eb7097c302875a84d709a4135475b88121d6a8ebd1d709fe14246f351d79bd2145473851d58ac60ccc29f51d386ee0fd23adc6270eb5474676c8f310816049416551cf8276109a8e6c4131d7214348654561807600f42b050cf8c56433a453c01f004610aa451c8a32092229a8e5c0572245031606280de89530e8426d84a8823b11fc08e47638bfe1d8a165c4930b1a0b2a8d2c5ff2349400e20490028ec7186c3b151c980be01742bc51c79e62124a8e2c6dd092616243a551c38372410c00990baa38311ac51751bf8b9618a42ad471f88d6109a2c5c6450e321c7c3a58f430b160b3a670c39119c11386270901898f3380c63c817b1a793c5e1cb8f16a37b00a4012822ca363004c00b8130a00b186c80250439f823fec1c38344a057184c8154f018c3a410a670cf01236130066708d9b028230028ddccf71822051c6f34a3388d628ca8dccd3702f631ca8dbcc691a5a05ec6f451b5829a379a874cc751a7205ec6ff444da1d211346b050e982ca058464a4c3b98763774695817b18cd30ee8748d5302d230ea8d9c1132129437e0a18d7c9ffb082c7fe4f1787fe0faa6ced0df1e2e0b6a671ca5b0aca2982601cce31b3a050460151b188160e4424951af96ba022a8d6d0bb00d208d28d5c0b5011d46a6195834a9d773aec16d51a7a31646441a24f1380263c4a8d2c61b08d618e28d1c563034615021afc03d06be006a8d0c0b722d53e4e2cf85a30b4e3e4a8cfc40b092546767f1853f070236428cdc0d91281466622491979df611928cac5770a81464e1a28d919b2215dc29f5191a31601841c381bb0a81463e321840b0e9146362a08eab0a890b7686f8f1705b9462e2a28d910375457e034808ca117099c8af80c31d8e422c149515f84ce42c40de805d03f2457a85bc5df216d462686a80ef02120a4a8c3c6170c46258278cc5ad0c0614d2135c5f504d63c6425643a588320e94252518587363c228c1c6531e833cf47a05181841608ba8bfd179214945f61008578a2f715947b150c5882643128bcc011002a04ca8bbc011041242ea864c08d00d6432235bc6b70ed53e867d08f06a15742ac79e8742a2eb0ad430e8636873f14a41cf4f398c9a3ce2863c5e51f9d1d8610887608eab164c3aa50538b7a414a803c627200d)))) (q (q (ReplayFast.packedGroup 6 0x1dcc793897914c10a0e26c8b6513b63b3c209861d0bfe1b1c7a7873d0dfe301c49f82b504ae03641418639055e0a147ca846701c6068c105845f217618b42dd8a6114b61d344734c0789b2187447385c921461dd435c91cd1d7229842888f630e9a072c2b18a5b24423fec1a7887d07ce080c8f94b658c3a17fc5b286c988521b247f84b6589b2215c2d88f6f1e561d7c74d90a3239a238245ac4d9239a24e242bc901116a428c3b8868520be3be47e488570b56274410591c2959b43145668b6516df14f45174b658c3a17fc91390c5095e0e6c30e85ff0d8e10a426d8ecf21c23b741d2812d0bc614f446587ed122a428c2b990b10ee206cc0d7868520692b36413853d0fdd2a0e51c8a83060a26e2561c4d923992a0e4dc8ac30c3a17fc4db89910b62408c79584c1136647345414ac393724314541c53d133d29362ff91de94970ba47d581211df928e60db8276939b102c2698ea692e70ad482648db897e12923a0c40b0c3a11ac3a048d79e9a3e822c3c75f0b0e3b6477f48719da2433a2dac0d3051d14fe83682ac885317fc83441b7885206dc2da853f036e176633b830a8a7f06dc214853f0b6b0c2452a453f94a617fc0db82f3135604844b944298852187451a88d70b92169a214cd4111b610a42db85bd0a7e273c90185b5149514fe2cb861104ce0b6c15481a30b7a16dc2ff89cd0eea1cd44e7905b149510a66a088db036e191c2ec860f23f20c4418b89cd0ee61b1c37f853f085224a42ff82b501b245d48d18284885327343b9861d04ce0d640699157085247542338a2114464674271845c8a7f27343b986ff0dd6095412b8f2f125209542ed861d0bfe0a441ac8f7d03de034c8ab808d08560ccc29f85630c6e0a7414f8d271a7e052c5e645d9947217644948d4111b6036415a81b70bfe27343b986c7050a0a0c0d182eb10e20c5478845d99a82236c0db86470cc2184413385d89473095c49482551a82236c0db86470cc218442ecd1f9062227341ac877301a61bac1448a210bb2288e2949020942f06e47e083c30459273630e921a92eb18b43ad49678ee21a147e448db8cc20c2c0db48c9856a036417082828e9b45ec5618f7e8e3f187423584d11fb5162e3169208859f097c321812b0b16471416740cb819603c22ecc1b705e6295480d8f65202114f636684d50e1a46a2104c2090a79169e269812323e2198a176d05f02463bd20dbc1b712e90a262ff871e836f1d3414486770c3a06dc7e78fbf04aa0bb42d38a39125a190c7c184b901b22b347a48f551445169e144874d036e3f3c2f5901909820bb43a68289036e3f3c1378ecb026601dc33882ed0e9a06dc7e78ecb023e17cc7818f090bfe27343af8f31205e28d2176c74d036e3f3c2f5920d051106de3a690ef051219dc30e85ff036e3e0c2ec84b9119218fc91187650ebe169c50b82ed11b6047c16c82d70b3e09542f586750982259a46dc4811e621bfc31f82890c3a17fc817919f0982162435f8f010d2a075c5268913053a11ac71d42ed8c7e246c176886a919321cc49687ad81b20bac67b45d98e9a0a242ec82d70bd648322ecc2890cee169c3d681b70bfe488c3b286ff149a0ad449445a79eaa0a220dbc74d04ce0b5c08f8df721de0a2433b85ff11921764154908b036e169c1ac82b311b629343a98a530d0a3f1480a886a949b469451048db8b4619343159099211d23263a68df70b3e099c16b82890cee435c46487ad8f5a236a464c28911921afc3a690ef03ae21c446b8f6d1499232627382888f5b0a2433b83011fdd17663a68df70b3e0a2433b85df0c2619d426085ff14a628d477a903485130a2452a45a7818643dc39180dd06420d0602b82528553099c14b80c321610a26154874d0cfa43bc30e864d0bfe169c2df80bd04163f3c76587af218e09542f585f504de197c14485d9096e46b4873849b093e068c18291fd1e0e1dcc363870d15061eb488b801b24020cc41a088c895070ad406c8284851316fc3a690c71f9e0954765820b21de17648d68289037e07dc7d683208bb3047c30e85ff23f2235c51a90a30bb21dc22d3c74d05523e0c2d348c99fc63b4485f45d99e36102c2498589231d169e494887111ae0bac06c830319dd0aa633e874d22de099c30882d70b360aa42ec840b023e187446b90a30ee23c6c269848e85531d347df90ef04ce0b5c8458df70b4e168c2cb864d096e457c90b849d093642c42fb830503de0aa420489cf11922d945108bfd0c5a41e2464c64d119218b48ce83ef244a0f92154c74d1f7e099c16b915f242e0c1485881ef0552190430e85ff139e235c85187730e962d9454142a9939e0aa45b2c07f10e10aa65fe82a9053a2f447c58c068bb312cc51a42ed85da17645b28b6e9fd314847f48fc8a44b02c40395069856a095c1779068a43b0d6c198521ba146235a90bc26f025a0b5a8f4c11703253fbe2408f2d1fde288a67ecc19029a33f28e8c48908c13db617883011ed9445e3668912a1470c0c8fa4f9f8c5a47a23adc53f1fc63e7a3a6c74d245e1d6a810c41320411d363a68974a0c30e6c25991f90bc61292755cfc120863fec0dc8eab002601640ff9216a037292c4e78f7f149940467938a4c8e9b26ac46b82070b9204843a64ff3840a4182794c1cb0dba3d3c1564a178816102450b4a57802a04c2361c0d90d2a) (q (ReplayFast.packedGroup 6 0x184c2d685f90612265c4608961040e41e2322ca670c2614842fc8707145a1024265846920ba0c244da864504ed417653389c30bbe483482e8a428e0f299c30989c30b5a17e47aa82f3061226d438388e4a0bb184c7e4875f1e6241727f0c18d20813d4e20484690c893b7e30989c307220e5c2d685f90bc63b7c469889d095a097c08f8f529dbf184c4e185ad0bf21c1a4e1c61114c91916322825f01ca189c7f043af81ca06121c8c61114ca299c2fc85e30bbe0ebc4e1839113ea48341d084e7095a047c7b7875f1db2230418489970e5a25821c8c39114ce17e47b7875f1e623b7c4f590991eaa27fc1848f3b132d426633c8a669dbf134476f4a378cf228da0fec6110bc607f21d7c3af1486299c33c8a510c22178c27681fd897e07f23aecfc90c250ebe30985ad14ce17e420589d906721d7438d87190e3a1be43758769075e10ac0a686528ebb1d74263867914a1423e095872c90af0c24906461390ae184c52c485790ae184c502507985d2460a837c5c924653e962fc85e31f4941b61d084ac9f1b1a5413b49cd8bc641e24bec427027640ba46ec5cd21b1215e30989cd1476215c7c688dd20da184c308867d12fa0e8c3b886851f2e274434a90c5144d419e00f80230859215e7c68856939b3e343098a5d139a41b27c6d0671f191b5e27c84f70206029c36b5067a0ce0b0c309906ea0cf0634237906d0c2626c481ac6130bf2177c1848df71f7e167c81a86750ed213048335087861237dc2cf8674a0f3136c76e4727831a1c9a46ec61311b941be4d881b712f941b6309861114b541a65028a0d0aca2822393c60508de185c393505d898e40c282dc5cf07c941361bf8362a083132c82e4f0d8bf63c323a4c2570c1a1d2275ec617098a3af2816c39b242540860f8901f833e073a4a3d049128d40760888ee69b2f050c6cb501b811a457c10882daa0233c647a88fc8a00f18248164ffb828e46d2074c04901d13f6e3258a229fa3182482d4fb78c3e488274ec6091d390fb615983ec8d27040c34945af8c0e45c215ec2bd0b5d3ca602c85789cff159452e4b7385c20b9441f4b6184be3ca479745dd8c52479a2d7c1fb051d137626e8edc836f3edc0db41fd89ce39fa0dbc1b7081207f47fa85ae836f07f430e825f0bba3f440db848108de2dcc1748b6096e717fc322874b16e517767ed85af03fa3f440db848108de19dc2ee8a2e9fb718742d7864504be17fc3a4870b03fa3f440db8fdb1feb19dc51745dd8b5e19147fa84c10ce617727fac4cb17293fbe2b289329fb7132c8034fc589660efe2de83be91930ba432742cf806a00c421e42b191923f220fecfb70b5e0b3c272862b082607f42e590d883fb3f142d782cf09ca18747e881b7018e11bc08f825f0586239c0fe8a61040e072c39685c7031a1b7c36e86e10d723d3c3448243056205ec27c4fd18cf216ba7e2c6770b5d3eae2db91e29f1b19e451c4efd8aca3dfc8578eac919315947c645af8b5e17fc1108fab14d11b9602d8fd08b5f0b3c33d81b7044211bc46489410c2247e430e81210b5e29742db8efd1f8916be090822108de23244a0861123f227742ff861d0b5e1b9436e8fc49dfb277436f86dd0d6a1bfc7a591d51dfa0acc069887f051e0814172906e9f8b1cb44744f919db21cb277ec5bb0bfe3bf27a9c2e91ea50b3e16785ff05863f140db8f91097204d47d588d505ea06340908d8b062e36c27c8c6771f213f1633c8f909f570ba47d54fb785d217fc7d5cfab0ebe3b64327c25f05ee193a7c8c221059e291a464c5ff0c3a0ad446490c30c71222e17a888a859f18742ff840b059d3e367c68eac9edb3f24869917a9eb33e447564f49819a03aa167c2f7059d3cbe12f8f589e0347747564eff93e613144fe4efd83723fec7e091c31d5645dc2b18fe30b3e18dc7cd82b3216d12567588f1b0929235e07289ec8443088427688d71a813bd63a987510d0a3a6c84346e58dfe1b92768c1491955125682084949d472bc41604587941645ec461422191ae0b0c11088d7141e0ba42c34e3b8742136c25646e588de1b9431c4a838c0245d2106d01d0372285c10690eb06362a0a603c25f0c8a131420590bc91af19ec46b89fd099a048476987711d621cb445f48d78cf628e423788d70eee1a242668ea296df3fd43bb483b85ca0b8441d4b65836e27f246bc4cd1da5161e30e85fb0b0d23262ff825f1191161e12f82f91e9a194c2c388d6959b30146ec813d1b3d2226170888892db01648a442218cc225b411048b5920216c479588b492db25b4090873d11cd25b630e85ff12d92a0e8448f7c92db097c17c896c8e7b17248b44695860a14f2292c4df203d0886110873d1371098629282610d291cf630e89a51f6e26da110ca3904422a0a377c20b0ddd08861108305060223a2141c6c7085108862ff828314d20884518840908d6039439e89dd1ede1d9437586c70dfe0a242118429234a034c19c894105660d6442bc61314b91cf64118827095e3a647968d691abe35bc18a831705a60bc42828d3910fe35cc0b485c104660f4462442219046209c2ff84d9218a36744ee812d0b623dbc3b387650d6a1cfc3638429128223a48e68a631ec61d342b18a5d1ff6184c43f90b105e201fc101822085072b341418b6f0d9218742ff88571ede1d7c74d90a30a7a232a141cb650506) (ReplayFast.packedGroup 6 0x17e43b387350a660cd478c8021054e1d9437f87630ebe3cc439f863f057209cc30c82b11f1218d451c841d1fd2065c22d85850b86209451890c5072e137c1ff8a4707ca124c1a781290256049c2a68001053a099222dc5f90c260a9c3b286ff05121d9c30c863508ce0ac451c87630e7e0ae42f185df0a920d3c51884df08b5175e309828908e60ae44ee42b18c320ac22dac58b147216b485487670eca1cd437586ff1e323ab431e81a30bae0acc2da84268bbb162c38a44738fba3a72144c5dd0572158c50884730512412451845dd8c260a9c2b282b914c5157e4c581b7137111ce30882b914d110f618d828e851318fc20482a70c3611ac15c86130bf2177c7e48fe90eca1bac38686ff05121d8c8d280d30ac60acc14781ef0abe0d3c4c5829f087910e62f185df09d223721d8c43d0ac60d3c2ee43ad831a3ec215cc89f07420a9c38f86130b5a10e4260889f0bc61f6c2668a391dba135430b85f91f921d7c74d906f057222c44a588b31e560c1444742b9854e185c38f8613087213042f1889f094a3f243af8e9b20de1d9437f86eb0ece1be439a87db099a28e425685ad1dba135413985f906723a747e88f7f0ac615ac2b6802108e61ce43ca83b1075a01fc03e8585094e3c1c36a82f305fe0c1415c88a30c723efc2338833219620c23cac3fb012a062c03e809d21223e3c28a8ba28e731e544a5879c88e711cc06b842c8e3f10e4260889f0fb6184c39c85e3054e135430888990e3e22e244cc61111311ce621c84c1113e178c15387db099a28e476e84d50c2227244a589d70e720c144ab48b9945e252c530471f8e3e3c9a2a5c7670eca1cfc37f854b05423e2239cc43909820a9c30985650c2e17e42f185df0e71227e21c84d30872130415386130c22178c2ef889f12e2235426a83a314361dd446e873f22f6290244fc2a70c2e184c45c889f112922e630985ad087213042fc85e30bbe135418288b9118e237479588ce8fbb3d447cb47db8872133415384390c2e184c3ed87dd11ae25144f7895b07461dd43b9873f0dfe45ec39388d8917322f430947dd8fb610e426988b88fb70a9c21c86130fb6257445d83a309aa1dd44f1873f12f245ec4fd47db854e1f6c21c86170c2613543ee889f116d22f64b383a2913f259c83747dd854e1f6c30985ad0872130430b85f90bc638ec7ad8fc90ebe3a6c8378891117a0c1479547db8872130415386130c221f6c3ee8a011186258c1108303133225144fb8d9d025a13544f68ac3113e0e424a2c4d30871236e4c9822112b91ce639c8f27069e1dcc22d86ff1f45236626989f091af134c26a89e0913f282c1a785650e71224e7988fae8e3f3d947bf458b88de28e229ec9b70442262221cc893054e185c308889f0b1610e444982a70a7a28e430b87750ee61cfc38686ff054e184c30888e704ee1c7c8bd8a2f0e4e298221cc4390c220a9c4498617113f199c44cc30711cd10e644982a70a7a162c51c86130c22177c44c87750e6a1dcc7bf8a4514c22b0c2e68439145d226613b8a4513b61a548628a2e9127184c44989671e6d224e15386130b5a185c2fc90230c26486430989670dfe162c15386170a7a28e42ef86630b86172444c8439060a1c9c4494899860a22623dec5e30bbe42d2393c4df1f49162e39385878c22283a2bdc5c9117d14f62ef8611054e185c2bd8727118640f43b9870d0eea1cfc30989630b0e162c29e87bd08da27b44bc91788f7b2dbc81e458b8b9a258c7cd858b069e227a29ec2a70a7a15ec3938611118640f43ba873f0c26258c2c390a5031a1ef244fc9ed11ae11b421f47bd918640f43bb868909f211b490589ec8e4f0a9c30b86130bf216b48118307060a22422bdc2a70e4e0a9c2bd8611113e06342e490e48af70a9c2378b6f208914f615386170c2618442bd9045060a08843b987710dfe1a143de853d11563ab44d085630aca41244d947bd854e15ec82287710d0a088430986111f9226622bdc6130af61dc43428fc90f7a18444b147bd8af61ddc34487710d0a1dcc30988ab054e184c37f86171d5a15b42b585f908de18e4375861104e6419c3de86d68af70a9c30b8f370cc6199c2bd85c305fe0a9c2ef88db128a23643b290a891b718444a848d993661bfc21c8ead0ac6251a455c5ad215122767238c93047638d23aec1352122082c1194645913a0be44554441898e36320c4c18907f5108e204846908450e462f185df232e116a153ca0d054e191452142a7854e13042f184411dba0e442668a5088830a9c26086110bc611041d088da8883110430989c30b5a0e442fc8ac314be3cac2acc30711c91106153839109aa28b2153c8d90eba1d9c39a86130ebe3a6c4bb89d91d3a158c1c88f3714be1d9438686451486184453286410bf2177c56185cd145a15643108409069e199c7f48441054e261a4bbc645139a290a3aec6110eba299246cc3910c223502383c623180d19165068987072223942e484d31db61dc478d9030872319144e18a670c2617942ef8391213227fc2058fc90ebe3cc476c870720321304247811f02560b5c4d64707861226b446c908f12ed0e463228a67146e178c53383910c8a177c26e920d09ce0bcc1848edf135919164e18a670c2617942ef86450e0e483480c8f5513ea13044f5840d1f921d7c798848f023e04ac16b89968e0f))) (q (ReplayFast.packedGroup 6 0x156c0928a430b7e283405e898705e60ebc10583a90c96055433b8a67201623940c6903f0ee63d3c1d085a90b9a297c0e585d1127a0a7412b80d91e6a28b475a84e3235a07bc66d45d180023ff484e82a9062e07140f78dca8ab7261c17983af024e26d410583a914ca16c41848a672016408c301860714b224f42dd8ffd037246b21d7c127136a055426684cb14ce15ac5164127824e299c2ad812514863ad408f83ae8ab7283451681550ab61ddc3448fe08ab7049c5338155145a132432743af91ca1cf44c3433781b2341a093c127023e0494521881b103219dc532855b0ba228b419b902d075e24f44ec82f3215623922e8c4cb02a9156e33b8a65024e047c0928a4302aa13b42738eb5145a283424090511fd62e547a98986875f484c2ce90d6824f049452184e7024d090e12f83ae830b18ac2098870824f23942e781271eaa0bcc4c3812514860e84103872d0dbe1ae439f897914be404c2e381cb0486153c0489206824f28b42e88155024e156c4c3412782aa28b426588e505f617441038677062a261c7968a6504be40040728127030a08ec6a545d18ba20494521815507423ad42eb84cb1459175e0928a4302aa13b49098a2d090241446db45d1824a139c521456d89da10bc07290511e5a12046b8455b85ee132c07285d0824b175c33b85d714ca156c18481251369156e5328125136a156c38e87690c7a3fc4178893d1f7e21ea2adc5d702aa04944da83090ada130c2ad456d8bae04944da8309024615b42eb412585d204940aa898711ca3cbc26386588c9f3b4c4c345d78ab2055453384c50bae1dc478d90328b0f39a467b84211cdd05564c3864f0c4629440aa8a4309a6239481f87711e36161c52881551486193c269902f1419193e84c8a508ba33cb46b5458794a205542c342a78b8e0a9a254c6430816183436142878b7e082c83e865e82af0e8c3b886851f923fc480a8a59127a07f443d4155895212c453284af13b216c47f58155136a0ba4329875f1db2193c4c34155a13212a425781c5130e12c45328feb141a276440d88190cc2402c0ab887b0416367408f85d1127a0a74177828901b2095c3b2876919f21b1c350828702aa05440d1807902d208b429d8c2a8ba312a40e28819103612c453284af13b2283433089872016055c43d8d9d093e127476785b100020aa447281a3035e06e42b98a59200e1cbc74d903f09aa065c90e8a2c82af0bc482f807f0ece1d7c3b486b51d361a840ab80d301b224f40008ec711ca068c1018eae82af05540ab815f207e23922acc55914cd12a626d8679095219ec53386d514ca174449e85591bfa175a2e8c6d50ab2000408f83a5103620642eb87710d0a17444da812f025a1d84133801b1bee0c4414881af036621ec52c82f11ec1174617485d08dab135475c8a2c8c7b3fac32a4621828e302a30dc0931f1e3fe2309c15b1939049e18080e5024d18462e783ee8baf1c5c4c345878246290a2b6c48f081a156e7aa8a2c88770df41b144398c42135433543b18c96476425643378002192c20984e50c56476c90942cf8ebe195a163c5290a4e15d2158c62321810a9e17a8f2f03963d5c12041f3800207bc0e781f305210a7e0fd81bc8423429416b82d90bca17ac13785970b3e08448c58f9b0652006a14ec0df225e41ea144c5b11f3107f67fe8267205646cc7be4127840e0ba41634001824e0a9c14482b108d6000433c81291471049e09382b10002178c0fe84dd054e0a2451c86130c2217e42ef8273059e48341848472824f049c30982a705120ac4235829d0c7e0004204861b0a4217e419b87650e1a1bfc3a5829f04ed0cde309829d0b5a42a4144429f8c3618e431a829f07610a763088a44824f0a9c14482b10c2618442fc8273053a28e40938a41059f132c167412785620a7415382891472184c2b28126866b31cc0bc8d36859f102430d846b0c7e16b44558fe90ece1d943b487350dd61c3437f8689066e419c167843b0ec646942b6829f0dad0ac6153861305120a7451c858704ee06dc158855b0002177c19a84e5210e10e44d94335866a0a9c3098289053a28e42c382b10ab6000421c8a3c866b184c1538289053a28e419a8587854e0a24308858708e516d630e85651eb245ea2c3c55b000215ae1848f548ab70a24153855b0ad625a22adc0010612161c1448001054e184c2fc85df210e37dc87786710cf228e42c585b50562158c51590350ab6061c810909f039d161e3088a2e8ad706dc4cf454d836e09da2a4c1b711490cd645587650bf2131c19a4473931206dc4db445b8aca11ca19bc3370ad614ca19ac46f08161bac7e48f3f0ebe3cc44be42898c26161c19a829d13fa0a244ca895f1f921d7c76c8f311fed0cd62c383350002184c2f189f3117e139c1d084ad1f92047c3af8f9112bd0cd61448994857304ac81b85db091d07f614e81fd00010a7633c80008513177c144885700010a26000861106123efc33c84b9141e257c45f885b05e20c04731426583464042000c2b9000228420cbc37b06960d34009805b0802024c1f3412988161c52093c18d0ec6260482040018c220ae453486131f920a9c094861d0002175c14487650dfe1d8c30881270cf904a615387650dfe17e414486350b1600043b182b914621c9c5314127857225ac29289848003175c30985ad0512) (q (ReplayFast.packedGroup 6 0x29841d08a0f218a276c40f8413098248742b981af225e24fc06c81b114b60ce46788237177e09dc473814b0396330466c831303de08b211bcf25222a30bc0b48cc0836316ec0d89176835f00040d782a88367130433d8eb5103e104c0a8812f15860e8450790c513b621f48af807f046e0a0c00082a9243a15cc09281b314b615c46718339183d0a0e507912f127e3e5406c8bba846f43144ed887d00fe3ad48af82d1025a2b0c530847d1d7213047f18345003208dc285850f07ce239c7c7805903a609dc77d81cb17c605945e64237a18a3f8c4ed887d00fe1ef422e91571f16049413b8293127e3e5415a8c04838f3ad4097812d0742207c20990ef00360d6c11b81c70b3e0f041f280b10c3508de105823705a9071e86289db10fa457c03f8df7141e44bc4d1893e82a33d7440e40d782a6061406b81510506071a191c039007a1192141d0c504ee0c141918329024a0d74561828286bb270436489008507403c2d88f6f1e561d94504828312710d4678582370bed0ca6325826714460c148628feb0652275479585ad0d023aac4e84329860a16c47b78f2b0ebe3a6c1d188e0864709dc00085f9060a431445a85f9060a431419189c1158616c47958a0886471b24092426d9f3a1a3211bc26d1d9a116a0e3c0d70373133416e4151830a054c06b8151032f13542668a2082a306140a980d709aa054c0c281c7025a27a40a8819701be245406c82ef19ed065e0c2815301ae0e842608151094a17a42fa85e3038e04b41918237025e0e9427681b9032e271c1ff89c7003627a430290b1074e39b40d18199036621941f98e3510c6289c80a86fd0ece1b9c39a85350a6e158c19981db078a39ac02d8b86832f054c0c280d7046e0c8c0e383a10982054425285f50bd206e47e18196837304bc09682f1074e21920cbc197060e232a0cbc8cb0b920ca20a8c18502a6035c0e3812f025a0e84257849d138e16c413b8f2d02a200041828623138e27a4191823709820aa446581a30b920ca41788865037206bc513819700363f44198872f069e0d743848a2b090a3eda194c5b113d218147d0415193d2047c06f89151f32036417787690d4205440b28ca8838f071c06b432389aa1fb211bc4d50fdd071e26084d50fda1fbc6ce40d78982209c4118d9d09820c8c51884cb01ae2504508912f01b20bbc13b8f2d01ca32a206bca3104ee039452a8827104600046ce82a903de3cb4508812d11d23b3c13383a1104a2084092846b01ae0bc443f83a7037206bc2f4862f00363b741ae81970661035e69f8d5f046e35740e3850b0356143c6ad8ca91a5a029c06b83fa86473f1c86289dd0646284413b800106510c8e86284ed082610bc245827707422b0c75a847d09ae04b409787210dce0ebc00c832306b60cc41a8834c88b717ac8cc43519422181453189dd0b6210bc47481d706a20bc4177887f1d5625021a8c1cb0ca638c43b383510e7e0db47b143af904e208c5088a6313ba006c1a2826d024a23a43a681cb14ba464c2dd887f20360bc403f8bfb03de07540fa85428653250414487650d8e10a41d74153830a26e4194854f136e06144dc85d7095e26444ca84d5133e2b0c75a89b3023e46c40a982f11f76213c821812508b626c20a9c9950c0a26442d886530ed21a840a988f901b205440b58f2a82a726442d889950c0a194c3b486a10ece1cd40928f7f1e5626c40b5904302a601fc42745d7830a26e475c84d5133d153e33d818513720ca626689aa830b0ca426085d70cf226ac265899f08263ae475a8f5b136606141a78677062a26dc13b88a9024a404c2fd85c703963db42a789b10e761a1480a8f6f0caa213c4c88a171f7506160c28eb48baf0c2419444859196072c51543a79e16192c00085f70832433400d43299eaa0ca433c84c120320e842f484ad1e5a09dc26086bf099606341d3848502f628ac13b88cb0396175c0ea80591f5a3e3c63545d79b8a438c63e44858d7e28ac13b8d2f1f5a075433288ca874f0c0446543298cf20b7613b8b650249055e07591d082ab0e5c1dd832907d1049e4b68320824b05540c6848505ba049c4da898711ca299c0928a43074e27648308a651fd6055a2b6c4b30cf90b762428127136a0c2440c881b024e26d40928a4305ba0ebc0aa8f55145a15b44c34485824a290c27384848ab747e42f282d4890b299c0e28485023e049452188e5130e172435384e31459121640c81251486206c0938e9913690e9e09389b5024a290c0aa83a7075e156c1848a6711ca261c2e4900b1db61dcc38684e3145a03942428a0c8ab7156c43d864f00fe175a327c55b0752049c4da81251486206c40c915f1b39175e1d783a702aa06342acc31717e50e9e2ad887b0752049c4da81251486206c40c83a70bae0b741d7915f00fe156453282f11825156633b85588baf0e9c0928a4309ce15621d3c127136a20640928a431036175c74b855b0752193c8af808d074e0714255464f8ab621ec03f85d7038a30622ebc55b10f60ea409389b5024a290c40d881905ba0ebc8af8f1c8ab70ea409389b5024a290c0aa83af0ab63efc4c38fcf21ce485c2f2818d0bae193c0e28df11cca44548768c1b029a33fa327c127136a3efc49e8e6305de299431ec5bf0cbd175e09389b51f9e17ac0928a43060a483453345d199fa398a2adc127136a) (ReplayFast.packedGroup 6 0x17cc2f0807b07620db4553823506d50db601b872c86d702445bf80ab158a009c2cc85a107de0df40d2911b06a605a4586423582d23eb458641d18b46164c11a41a58a5214ac21d407b86ae2dec1008b7f01562b142f385f10a4e14b48ab84b904962b7c1b5845f017a2a1c018874d01f607443f08a1f10c21c4c03d84a703b206940de8b2486af08040558ac5049b0e248ac424b877a12da100c0ab158a16642d08201161a04440c980ad07d508065bf80e702be2bda0e8c4790b1611ea073c0ab158a009c0b2816915be2a9c01c83ae81570934055851516f902ae1258a870166039c1008b4101562d3c07f831716da3eb40c981d10216046459a8adf16f608e41508631017e224444b86d108d21a6a186c5151619080618f824c81cf02ac5a7827b16b502ae055831d161a0c445b6816b02ce2dfc1ec8aa681ab057c5bf40ab81ce1aac00f86c9166a00cc06a830d1682077418e8b0d01fa080411d8aa707a202ac18e83c081570c345a086c9166a007c01980e70d5603540ee831d161a03f4100823b154e3e3c0558147150d08061008f80861b0c64126cb0d02922d6a125c14d16b503565bc85270a5a02a404e80a316822a9c54390630e5e2d6c592821501a908061b2824c81cf1b2400f8b350066092c56f80f50ec2080434680e7061a2de2073cb3504962b7c10080e70de20e241be838b16f62ddc5c084350a8e0d5a186c0a9014e2d0418c8b0c81cf2cd41258adf01ea1d8400f80330d3a080434685e70be617b429485e101ce2dec88d832f16ee0c3484d40e7966a092c56f80f50ec2007c019869d04021a3408d80e7085e1d345bf8503090d039e05f80f501ce0c361558b6d061a1aec5a0420195be0d94126820117020db45bb83d307aa2dfc0bd8aa6840308041c3436b86ca179c2f985ed0a5217845bd836b22361c82126c5270a520932125c24b16da1b541868b408dab092c5b686d50d77029435d46d5966a07741258b6d166a00cc00f85270a521b6c34683650daa2ec45c046db81fa1aee1878b0c849b2ec4126424b966a092c11c831b1681092e59a86bb06362d040ee86db16f202a412546db966a0c6c5a081dd0066007c29486db17021b543ca868d014a1d8a3cac0fd0ec70c74586476183c2452c5c0474d885e14a42958433086e2dec8268b768e7b455c56f46d586ca1b541b6844f16ed1ce62f985e105264232397c06721e11c861978b768df302640528aa08cb31594092448b856a2142162c72f02b2056c54b426584ca262c16282f7060222ba162c26505e6168c2f982d484cb149c32c8529131a15c42948659130a149c4bf8565058a263c132848a858b196416285f30a4e164c294852d0bc202f433d88450df215c44bd8b75062a0c5c245865f0e422dac5a58b19037a0a4c10d806122b22a4c8a789e68e3f1c7c584472f95aa05b454d472d804e14b4295806f0186006a393c5ad14b9122e162848a8e430b1429385290a5a02f40e085710df2122e5ba83150915196632c88e88e3f442c5824709969a2c240a4881321fe2b0237ed0ff008e45aa32cc5290a5a075c29386f90ae22cf40e58a62858b1be42f985a306220b5418d86c9063a452c2948b3d16d62d2c58c8b750cca08e445788a10f4e0b141558b0115d6032478580690cb11b5e36b8b0e8df3149c29481251cfe298a373c6e706f20ddc5c546e7a10a2e6236fc5270a56443236bcb050a8e2c6236ac37306f22dea364c5290a5a43d2361c5290a56138c1b146bf964e108455d46a7950e2a342108a708ccb1efc40b81cb0f5519660a58a928c9f14c4593461b890a2c621ffc3ff168d185644588fe8c23263c47a82e312a517e617488548baf3ba4044453f8a7e051c09e8ab68b9f07fc16343fb8a4e14b41fd45b1960e085c585457395022d6c1d58b5e8a9f29dc5838219160514fe7af8ab88a6f0e34163450f83e20742245c5930b4608bc2458b4a89af016c02c82c6891717842f9829116ae2cb45b58279042e20fa1ddc3bb068d113e294852b089e0d8a242d121160511f68a68b0a87ff2afc2108b4087f707dc0de43f3965214c45be43c1961a2a1c09e8af6875f032449543a584f609f470c435b86b629421c8d19b14210e1e1c582c686bb250c49b856512750d6e51c8a0286a30e247a2432994722942168c59115dd0a0e51c87ce846f0e1c8b241c78c2e13142ff858b112643720d9c58b0c7106c61ff83e6835f00f401b851707cd065e20283e6830b0e8430841538b9e0e5c1f7415182a213242678a3482a328842628a1881af06140a980d702a206bc0cb84d5145d065e33d8196835f05445348a31099619ec52a415182a229a409281af104e208c20984c104ee06c4000860f1282284452e80d9056a41846ce89dd025a44bc19c83911fc6340467384b11f1644c20d8c1af1046209c209864b09823ad4096812f06a106be33d81250c5a298c30a85eb0bbe130452a818d1d6a3ae42598a1113ba06bc77e8a5c835f0494508858b14aa09dc2db919d035e0fc42db84fd0e523d2c8ea82b3056a034c1498940835f0494508858b04ee298c1f390e31f1e23a402c86e5039607546e341518372431420984c12106054433d8a0f15863ad423e8a610c3e071c16981b3035e0d342dd91ad2386239c0d1893f01b2183413b812504ae072c15a853f050906be75a812f1586))))) (q (q (q (ReplayFast.packedGroup 6 0x19c53983d902ca2a42033c09f008201ec894808115260264537850f14f60f545448547021200dc1d780668213011429385290052202c2988a7880cf027c020809914de44a453a83d902be2a42020c04100ce08d2020c09900ce044c03d852d0a4e418c54e80250b3216841f7804116660094033852d00f6149c8318099153a044c0208039155201140408ab30a62010c04a85f30bc22ab40c88195153e07c43648063154604241f68a94832b0114192853103b61bc43558697032a0cfc13984210dee2a520c8c4010132019c03d80811566064421d404181322aa4022807b01022acc29885e70be2149c54b8041071210045568461086a064450f404181322a5c022807b01022acc29885270a520104556911b086a28942a3850f153d010604c8a97008a14c403d8041012a149c294850f153e076c2a386f5101a1ac409b81cd1545044e04c80670bce17c40d2837d07a62abc089845f0a162172089c09900f6019c0228081156614b42939063153a14c41be83d3155e2ac42278aad09e22ab402281130842455c54a41138a4e14444fc406780ce025404940818716173a03dc0a5014e1be43478b4500ce393c5a440658b42166434e404580f60e1403d8081008a107c0898045051607840d6841f00ca1b2455e814714f50a2e0d6806510022b42089c1130a4e14b483186c9165d06b6022841f2206044e36481ac808b107c03280450516044c84a8afd02b2455c572428b808a2b2c032807b070604ec57e828b0d5e2a32145c04500ca051c565404580ca011427a807b07061b7c293852b05160fd41a3805b0276249c0a3909115150fd603d83830dbe019427a83c3028e2a2a145c065008a13d420f807b07061b7c293852b22660a2c089872f027a2a2a022c07b0a4e14ac02283a9069501161c1807b0dbe1b9c20f86d5094e019408282b300f61b7c293852b22260d2c02f83c322521a6402286c107ea2a2c09e81470e5d1a6600f8021003a1a6453844a78d92129a36ac6d500f5107e03d83830a4e14ac39086fd083e0a2c549441f80f60e0c39086fd00ca107c36f86e70a4e14ac1a5837b07520f0c5448a8d151629fc01a863309ea029c39e915714e2007c48e473d951200d454685e70be2118453984350fe2459a390c5a30a4e164c294852d03b21c840f681e703c22c7c598911103791c860ec85290a5a2d5c0ef81d316791bf637e8065083e01ec1c186df0dce1c84032809f003a01ec293813d06f61b7c293852b22260d2c02f83a90e5e247401a911f22ae2b1a397cac9212a2bea37ec06500f60e0c36f86fd028e44ca390c14700c91bf6032807b07061b7c889805f212a04f4493438380ca0e0c547814b16cd1a6653c910314fd0e0e1c1869900c91ab657f813b159d1a66567814916cd0e0e03d83830b32168434c836d21fe1a7601e83e88d231a4457f469995fe0194348c13f16cd1a3e052809f14f9129e01a8033166d11ee36d8b84883f04141ddc10316a108d6053878c818328e4482406580f6019406083bb015a16642d0852703261474284837b07c908c6293852d1f5a06fa0d4c529083e196449c40c181820194253807b03520e145568a95156617cc2f0831d154a0a4c551827b22a506a655785270a560a2c87b8a6f1532051455240c1810201ea032c07b094e019454d40818a56149c89d40658a56149c89d869d163211ec58181e7004200dc01585290a5a2c441bb8231070a2c4c3478b070e4202a403286ad0d222b540608f0b00ce153c87a8b05046a06a2032c36d15da1a6458a85270a560a2c1a58a7707520194040468f9622149c295868f014629dc1458b148d1f11ec2878231160a00cc58c8b1106ee2c0c0f380210dfa1a3c358831b16122c1458c81e70a4e0dec8ab86d7039a2b5237ec385162603ec8ab8ad484632ae437e8a77046214ec7af423196221bf453b80a315722c641bb847b1606079c01080370056168c2c98b070a9e08c43c2872f075e2b5407a8e9e8e5f14fc53b46fd8dfa3c92390cb090e422c6223dcb1908f62c241c2872d96261c8631981248e2729dc8aa8b0a88f7440c55c8b1508f60f0c792443b887629421b5c50706d51bf61e18b148db72e4c21a8ae68dab149c1bd43bb80be444a1c1c5270a560e0c1dd46d1862e19d2361cae90d771aec218843315c11aee5c1843715c91abe293852b00d20f0c77b911c8d3b1b7c58a44a780f6129c1c191128d3704640c9468d8b3216841f444a7812201ec2cc85a10a4e0dec1f4447b94ee0534585430d8b320faa073c1d3167503561bf844e80f72df403d830d01aa2bdc03d84ff01ce2dfa06ac07b09fe0352100c5e70be200e401e8460815700dc80b407b81562b1423d8b0d022201ec10085990b42129a23dc0ab158a11ec39e46318166064a25fc3bd097d140e1c48486894f064c76280bb015a1b0c1f4447b81562b140ac816115ee0db4553443b8a4e14a489343878d5e022211ac2730ded08065be84b904022c340558ac5017a0d5c54390f70469080605e80ab158a0e1c54386fd04010f061de8d56870f052c5ad43578166022400786ec84032bdc09f8b5a80f72df45bf80ab158a080403d835703562dec2788b0d06d7044477743578402179c2f885f30bc20ec411a8a87016e0ef404780bd097508d657b814516b501ee5bf820106ae02ac56285e70be2) (q (ReplayFast.packedGroup 6 0x1b847a1871d0ed6124c2bf8656804f16fc1168233033606fa012c3111f9d001e6338dc104763732002c6051ef6467a001c003000a09540e640058f72001c00282e90571001e002802b05723d843af8ed9004a1d9437f80270566014c00381cf0c063cbc30e828b0c6d00963d28f2f0f75001600282b91f9200aa002c0050f6a1f1430e878f004a1f1c01382b300a6001c0e782b90056180c2d685210c7e1d9c3b287350e7e1bfc3a5917b136646fc2b185330c7610743e040278006009c014828e805700143e180030056013c7e0880e809f015415c80030002013c3c081db0efa1dfc3c482e91e5e3cf4343404f80a20ae417380550f723cbc7a1876b009e194a02ac003000200ac3cc81db1f821e4c3bd820505720b9c3c58f4105720b9c34387a480a30ae40018029005616ac3c8807c809f3fac15c4005846a000e012882300aa04940d3881d0f4200143d88051009e000c00380530126073c3dc82c104ae0ad430e807b06121f0c171874316c21b7436781f080f7323411d8e2880ab1e8418087b8800b1ec415c800505e61e8418487b90f863f74171874305021b740f88f4f01ca189c1578043856a0492002c679005200ac00285df00aa014c31485770a863d5415c818f05061ec430381250fda203c03d90da800b4064260920d09c23d543d882b9000a1fcc3db87e30fbe010c3e6400580a2001407687b1024a1e843dc82b5054d0ae60d3881c854f0c040728d470636353a145c0250f4e158c2b291bf0f350a0e14188068503081c15341a78cee069a102c207040a1dea0dac0d908de34120d3c025104501ee2b28814804b0494145828100f61ee415c880f036a014c02882c1004a00a43d88783034e0ad4706821b17e906d6027805304a61e841d187730dfe014416086170f621e0c15a81b485730a2c14085bf0f5e082c30b87a10f861ec412cc2e104b10a2e11a828b0f7208843e1428b846a0a2c3d085c90f121eec3e282e51fe50a06140881c852b09fc13e8c0484b3096475941b58bfa00a40da8e070a6218da145c027005210f48de42818faa1ee43d0812504420e8c3e18773046a1b1c21487b0846b009c014823180023b1a0f8c0070fda482c40a41db805200ac2dc8544839b000490741b5804a00a40158e0f1812086472041ad856a095c140419580623dd20c8ce1119d209fc729418f8b5616b48f1880e826f3cec2c682b8822705d40b68d3a821331dc0b88c34815736f413f8dd8812b36048358d2e81032eec65e813d196101f62d685b30f0101ee3078faa80cf088c7de4043856a3e1201fc04300ce147401f80670102355c1de8b1b00f601f2040c043012a1a6c08980ab00ce010c01f85f30a4e14b42f0911b034a2e4c5c286db026e418c0408291173e26fc084818e826f010c08980ab00ce00fc04a807d0b26168c11785f30bc204dc1498230826f3c9408883fd0369044e05e803f097e019a055c31d008501f65a4809b155d019e033807b863e010a033c03f012a44dc87d8aa1013a2d12021c03f0082019c01f804300820f8458a4043807e010403d8043058a2bb203dc07b008200fc0078e4f162901ee020803f00cf0254588809d226e2a6a021c0250a5a14ac055403f80ce028401f804300f6446c0d2811316862b640508b47086a0104583809522b60284022833307fe01f2089c07b0086446c0d28067012e010404a80450666149c29480810226143c18c8ad515362c4c58c86d7161e10d451284851f1e440c29f411380f60204021911b034a01042878113063e2c242948b1316321b5c31989828227143c18f871e8213011429386bf0842162c5688ab50a6228a203dc07b00cd010e033804300f7028c0208b1101420c7c5a2404380f6019c050809715420f540218119071200fc2f385f107b21194241407d80fa0cea03dc31f0087019c050809700822a6c58383d907aa0104040850f0dae2c64587803715aa0e2404a80450666179c2f885270a522c5c2328437144a1fa4242813703ee1ce408a8350807f019c020803f008614642858b148087028c020851b162100fe2f385f1007e137c22f403f80ce010403d81090086044c01f8ad50a262b9a089cb130a262e4a021c045066616842c98511079d00fe27680a1008200fc02180450a4e14a428e8b07161e02042878325086a1b5c1aa89c5144a1a8c19c871108f1042603d8067014601042cc85a116222e3428083e480f7019c04b80a3008a14a429581a522562b8c5558b8b17220f7c5c7843302e22bec1b68ac90842063a033c0671512010453b810914de026c03d4109808229dc1ea810880cf29cc0338113032205ec53741918082438c53b411382e229d2033c067008229dc5488113151602a453e850f14f606540c88501151d06565388a73008a0ccc2f985e1022e046439c8a7f0d4e29e414a827d11dd06460208a77012a064a089ca9102260f6453741139522019c539804114ee027404d8a8b14fa044c0ca8191151d06560408a9314e217cc2f081170232446c39c8a7f052a2a348b18a788323010453b809515e9044e04e8a8b1522010453b8507085e10d454681190a05042654580a900f70c7c53e406780ce2a2c0548a7d00820c7c53b4067808229dc03d8067069e16642d084c107dd01ee0208a7714e60db453a817100cf0dac5484041813e0264020912914de) (ReplayFast.packedGroup 6 0x176e7c783e68b9f43f433d84b6855b095c15a81cb055916be2e6864d05aa0e7c2f5856080070b5c16c80030bd6167c2b040039d96000a2d6cc691afe05b469645ab828605145d9408197d202022c1cd171b02058462a456f8ade05cc0ae816f186915be04a815b02b230fa089c109022605640af8c4a821315bc08981088adf313c687817b1b1910d620584c5086a47da2acc40d09a2123a2a5c5270b7616a2158ced91d36097c17c82b08a87030c8384411881617fc2084043808609da089c15b02250d0602e83408927314c6bd81611a2506862fb81a10b5109c60088270890b1214249453f81c63da40ac816118bd100e33084c9080621aa264c53f098a132442f453f90de130c43444938926215229ac397042717341f441a18342084c138c00f04e1140639284f8896300ec0fa8062833b12c48d3834503390e2e1c58500899f05340a58cc68807133c43044018806100403145338a66131426489108a67246c2678912854f24bc49184c3123101e603c8de117d501e6153814900f114ae30485348a4323e417c88f08a33304c67c81471bd1087610e850f8a6221da283c44f11d9140e02d806104a5140670a8219181913f613b830505ee001c4dc44e1899a132c2638a1c891b0c141838880890b121424644df915e0c1444642ad8c460ab20cec19d0a8912c600b801904e1129e691816118c1124e183882e891b211417a8834890b0bf417c882c855f00041338eba854f18846774299831a4392142c2690379083e1758854800f19ec00341b38b8e47ea015c5ff0365001e092802b000d053e2e6920b1e46412400c820f033215bc15385448177082c764407f8906101475180bb064101e665f814b1779013e15a861d0c7100ae33b835b1422102c2ee4007800e19dc52340078cf600ac87e804f04e619dc1ad8079041616fc14e865f0bca3f3c0128317062a3c44764829907a2001c06c818d1989001e5098965118a0ad40c6800680f319dc50886770056013c43f827300f23b0489787ac80f3277406c82eb00fe33dc0468c10805719dc50884b30962013c33b807901b200ac4e9860f0b6e277c2c589590c1a095c15a861d050900ae09280790cee1214307897f0cee121430788df096228e42c5804f01b2183412b82b5060218740c686390ea61d443ac87030d3e1b2c344802b055e13f427c83ab02e2053a242c4b10b16013c06c860d0cee121412b82b50c3a29742db82858c721d4c38186c50056412c14244858cee262a03cc4b30cee277402780d9096219dc161833906b60634092858b0056035c3759056809f19ec33b835b090a0ea416180d71282099c474804f04ee12340c6887f20360c040e2807f0ab2306a027c677009e07f44a0404f891a19dc52e8677142219ec33b835b031a082c24282c3009e162c06b8941038a13e41338df70e52009418b92151bb9013e10586770586250c02782671bee3ff40d18025062a047c7e8833f1d921cdc06980790d42053a246c677091a21fc84e8940891b19ec33b835b090a06341d4821500fe12345f8914522be0eba246d0fd0cf60ea433b90771d8a0c5c1a6916f183a243c19c8936890b19dc4ee86771f8a2502241c05f12a911e630589350c1a281a22dc5c52019113e30a82f90606220a112c0b7044a10f65ae9150846b029c31c8635046a3f2a21ac5850b061ba2216c41f098a3ea2212c41f098a47fa211c623083e1c742628641081612342c285890cd61d243b8441f898a1ddc20ecfc30ccd105612f874e8593176c164441188de3c02046c08d011e003c20843ff80d204c2108c40b114d000e0018210874f000c1d343f580063672106c00304190d7e001835e84d7000c135435380060d4a1f6c00321110e7e001839e87b7000c20a43d580063ce21dec0031dad0e76001839c875f000c74c43a380063b8200dc0030035018e00180628717086c10b8bf8870b191418182fd129d0e0e2d685fd1f92152c795424385ee090a0e3c4ed038d069e3028a4a823304640d3437d8bea116a1b5ca3911b50b162d282c486b3042c0c943558bfe400a1a8c4d11fa50d1e1b3913c830b139c0c2433f80020d6219dc0011f990a5e00082968527000414942758baa09d2173c00121150b8e31f85ae858b165c7c942b98c863382154c00123110a9e88987a8851718b446e428380020aa2140c2e9243d003601b803d07ce1304140828b001a13ac1d083e90b9a20143d187ef214e0c1c3a387730ee21bac7a786ff0d0a0a0c40f90fd0fb2206c916881085070c1c14185d5205209da141cf6f0f960f1c19984230fb100360068eb905050a460ad8c48801b0a4414587c900063ae43fc800b001200343cb82a70ffe17347cf42a78c3e3c543e84291807a00dc1cb83e90b9a3ae414583e709820a0c3fc87970ffe1f44183840b149e1d1a145c809051606342e68049008e00ec0c986651b910a2e01b803d07d20e8440482838092011c01b803903263d9c0c68f68850316442ca83e8846b04140818638840b1db46ff41f187c60f6c2d441db821a03ac0778459019907360ee803101f60de412441a79d8a121a0cdc069093604ca0c7c05b00b215da076c6170c3e28fa03ec5fb0c0a27d203dc23d047638da02acc89190208e464d405380020a42028c5510ae1013e4a189bb0002099c15482da805710b42e984248053))) (q (ReplayFast.packedGroup 6 0x11348db42699f7209a2089c11f02250d0e05985b6839b0e641a140218042073209bc4c7026d0836000820c8c2b321461c816f18a50dae0b2816918910d6e528836b06b50c362d0830c83cb18540f246cf85460a846a144c984762ff21e2c3970789100e20184c910e90e161c286cf13760bd44c646cf870a23aa360ce711b7204fc6ff410382061b04662813f19651b0608181490d81040e67b8de70276369a07bc10301ee3542134c1ef03ae09a402946bf87fe03f20fbc1f705091a6656d80fc850b0a140e1464598622eb40a08c5e8c7700440cf87568b773b2c7de82d8816302c47c745b7a2461bb21dec3bd21e110464d782e112590aae2088c78814b191435f4097814a025a13fc27f055510b62dd86988147028c054809d174d09fe13f8cdd04f2332a052c0a5085916be65a814d17c115be2b785b6847f08fc31d815b0b5d18ee62d8159188901ee03d8d1d18b605e46d6407b8c7601ec622463b82e605b46b2453f827e04ec67d4487809a0124243449398da18ec0ad815918810a46249829102b6056461c429198ca05b4694423f9a6a31c40b68d8683cf079c29f82911ed101ee0b78c9680ab01ec02a823f1c911a9e69c817918e916ae2d586a7176e052c66f45ab9b9e2f940a68cb8879b0e5c2de83cc882310442d58c4c8d4f051c0a48bfe8d431a843538c11027a369a353c13f0d4d1b2e6d58cfb02823052364c5930b420f1a1e7c5930b420f3a142c293050a0a3a11fc23f1c451b1624d84ba8d83050c6c543ed87da0a4a35fcd3d1c0605c46c7427f855609fc13d8e068c7319e424040f9806203e22d5c1651945079e29f8d2083cb079431c8e0703ce390a040ccc3029a2fb203fc07f010216ac5eb8cac8d6305240a58bc08d5f0b8417789508d570f9c2ca85a100e51a9e0a58bde8d43379c5f881451b151a7e09a809480f701ec02a469d810a021c1e24699802206fa34bc223045216a2347c5930b4608ca343c3c5011518867008e73029234322c8c5951fb10e362c8922a81fb0e3407e8cc4871b46ec0a58149178503f67fd8bf0814f03f405342ab9c1238fc13e8cde84e3353472882ab1c4d08ae1159160832309c42fb40ab815632dc65d8279197900d601a819119e609f470a4035832209ec13c8cd0805f00d4019802f18fd007e7b9838d03f5007600f8023003a2efa287d0f9212e188207cc0350a1d029e0538ca501f232ea335c1d903aa071a333cddb1bb2377c6de821d17cd0d8e1b1905a83cb18e40f24665803e008400e8bb48c8b19140ac815f1aed191669281651b75153e30d854f10ed190e022822d14fa2cfc5a5821d1639027e15182ab1c55025604f80948c1700c4305463b98ae058468c460382d230ca0fdc5770ae207ec8f2456f814a180a04ac0950ade313c0bc8d0e8b6f16dc301460982b2058c0b28db281fb03f430445b7815216da31cc1eb03c607a430a8e1283cb18540f246218a5a17da30ac1d921e6071a0f2c1e503da382a306c21710ed182e019802f186d160e0188582815702ac13d827d1b7d17f62fe8d9b02f2344a2fec17302da351a2c1c02f186903d60f682ba814f03fc07e80f51a55027e2b7858302ce058c61940978bfa319404b8be48133026404f80a3013a2e8a04fcbed012e31c204cc09f014e02645d54609820603dc65346039ba2333c64345fd813e02645d345dd99a608fc61445cfa04e091a2dbc09b18e116be0b08d1c8a673a4427a8e948a1f00bc62144b38432143a216c09b01422e8a208c16902c235da15dc37905750f2e11c823d184d0a9e29982a686a30c2c19043198632014c83182270022424a156c2f905fa22520ffc6490c9613aa0f0c5930b420f2a0efcbef028a36220e3c1c703be07ac0ee8e2c83bf071c70f81e11c85071e0ef81ed03d238920a8c46d06a100ae20581c68007000c87e84b322fe16dc307802b23160ee400381250c2e19ec16e8277038a133482287730dfe07fc2b18f0503762bc47d681510086180431c8ddd09ea39720a8c6ff0dd62424208891e8057001c09286170cf60b7487e80030cee082c13b84fd053a133482287730dfe07fc2b18f73078602ec18f831500f1000e87e860f0cf616dc33b80070586000c092827709fa0b7430b85cf01ae1c5c3b986ff03fe158c0a889750eb600ac2f5802482a309dc06b87170ee63d3c09282dd08b610b4156414f899e3992001d0fd0c1e19ec2db800700060bcc188814f00571204161812504ee185c0a887170ee61bac37f82dd0b5e29340158043122916be09281c5121227a4021846d1cbd0df654181ff1251054606b815083ff2a0c7568908829f183c2db864d029e000c179867b0cee001c22d81ff06fa461c78387731e9e0494156c277214e242415688be86fb047c194842508b60b0c1be8125065210b606b829886fb0df44e54425881610b21bec32908b610940768f070ee61bfc092802b0086247a0ffd0fd0cf63ad425b407f8102052c3a240038b6e183c877807f000646540ff867b1f5901fe87e867b00fe12da195c62d08c107fe57883211bae07fc2a0407fa1fa16dc30790ef2316469c19591911fc619ec24d807f0b3e3c3c1f2407fa1fa126c2db860f21de469c00b918b1fc6464433d82d506fa01fc433853b0edd01fe2db860f21de469c00b90fd0936462c7f1867b232201fc2d7919500b2) (q (ReplayFast.packedGroup 6 0x962107c385132e253c4dd8423134d051e175814705c2122c10742e5890a0b94175850686df0dbc1bb8e8686e30dc41bc8e8482833694607814119e90d76290835c82cf059c1c584848d630c74884807e8d4f4244353915e828f0b8417588408103051c3588080841f0bac170820f108e2144015884a8df304f4607427f995e04fc65d427d84fe1674666829504fa05ba37ac27b1b2d1bb611e8c7a8c770dec2304295852a0864666414799e6051c6f14199833218ea34cc0350dd9051e0a38c0c8b6b221c4788125121224e42da89328a7f1a6429f447388e6283a060c0c114a104ee6cf8ce502763762074c0e101be41fc074427d84fa21dc2988cf08b0f161c44e88848ddb33d413e8e168dd338846414067816a019c1db46e7828233da36fccdf17fe05046cc45019126140236ed12f01be106c761404f8c02013a329c65313491b6e37f82348d7f0ba437c420f96e6083a12cc9a504b22342357c6ed05de0ba444142fd8d5a0bf447e46ad85d60b8417788528d4f09440934653844225ba303d12b07cd0bf617082e510790b3e17e82ce8b13185c8fa42cf85f2226a158c2f90c46097c17482b11e9a0b3a165c433086235b2164c2c905950b8e30382ef0ca60b8c3af8589238d1a6634c813f0286332234cccb50292363a29fcdab0a7e37aa333c6ad1629173e8a38b0a8a3307a42e744cf8a32133c5f9814917890fbe72d8d6b054a38e20d2c599034a0fba0b7c16f1ccd184e6d18cef0282302a0b7cdab02de358a2cecc0519ca05046cf439ba24a29420fbc64b0b2a16741cd91ae82e335fc0b88d2c82b307dc0ac8df08b0710cc2188d328a6714cc6c0817d1a1d12c61c08af909610786022833303c100d605584f500690a565dd829517ed157e2af8c9b1ad205b46d8455f8dba317c0b78c488ab7156c2378469122d156e481846d121514ee29d855b1ace05b464c455b82de05cc62345038a0637b42818d8902e631ca29dcc5d1b5e05e468f41f782b207da0b3ce791c36398460b821d1ce9040607d8101020e329a0aec16702ba184a0b3cdb302ce31820acc1590c12348c0b58d168a6705c40bb8d2e82b305740ac8d6a82b7056c0ac8c3c8a07140c6d7815b1931140e0ae816718b913be04685e10b26197c33e4335866a39c2270cc9d1ad605846f8408d811a0b72255c14b17a512960a4814b19562f4c4ce916a8823104417882e91099104643982e5135d0ff636d86a723d90d2e20882e905de23da115c31b00a506d61a6834b00c22bca046c08d036a08ac27086c0845706d4277867d0e3e06d436f808d0a86138419a4225845602dc1128d56878f43f484e8026844b3ef41d941f79b1a05bc69d41b5811a13aa0aac6fd1bf102360aa81b50cfa3b0404641b582aa19f431e85e3095505560fb867d036a0894277831109460f1c097812d22de43bc771801b02aa03f21e3c225063613bc251855e844b46848d980fc836b19f40fb863d0b7e42742f185e523660c6c1888225004a0f1c27986f5036a0e121e3d1b301fa1c441e9863d0bca00942ef909d21fa1afc1eb801507fa45f47cd86af0c4105561e8915f0b7a156c1e3859f02a90cd66ff81491a1507de33e84a50e421b9c19081f722de1a641a08ee683ef19f425287210dce0c8487e850306823564299904f15b61bd487e91b10a760d2484a809903ee007436d83350156160c07a86668abf46c42af86e923f11b9e18a90fd0c960c2c169855f077e16f4775912f0e2d157e279811f22be1b9c42c855e8dd3000489786e901fa414c02d916a8e4b20ec42782eb11f11c8625284ef094619f431e85e50e423f3c39241b5899206d4290472585f61bd2390d09d225e16fc87e830b1dda173438bc5710d5e14ca0dac1b516e113262648124894b1c8433e8321094a1c5c34c44a58e4219f419083a10c9618f42df85e30e2e12941eb85a9044603f2390c3a10cfa0c2c39091a10e3d1c8631e85bf0bc63bb418a83d704491c7e07e8717a12a44bc1df84828d5f049485386591fde06d450246118c221abc38b82fd11011c5e35788ec8e2302dc84842ff80b63ca217dc2ff05f51b9e6ea871104361b9c5f847119846086c7268dd28a6714cc700448d891a113c47a40f5820e03d2381c70308de11a44664703918211b445b466988b619a22afc55f029637e237ec1491a090236081808d0d411be617888368deb39ec73b84f51bdd1bc62fd903a8c6f185c8568636844b192c25284ef0b3a089485046ed911222b2374d12f22be03f2255c3a109551b7e7378de709e239c2279ce6f1bce13d473644ef89de1b7c27884f31d1513be6fc8dff09de37d2373c4f518411b7e74784f51d25089611285908b6f030c03a455f9846457c6da44c98abe28421e5c221036e284217fc2ff0b6d07ae1e584c883c707ac0f181dd1c0913262648239047a2e92264c4c917510f2e1e581410dbe08e411e8c508dbf315411d8d9487970f2c66b823b18591b760b981791a411b6e36d816302c2326a36dcd6902ce31221b3c04506e60d9c5c446d58c0217fc4864615806e00f41f3460391261c922fec01114ad16de18388a885f726e417d88e886d743a41b58d7302c232820bac17518d5129e2fe8614889b0d8429a4113822631bc699816d1b09044e0898c5902c2346a089c15b02b2310a084c1130212129c0b286028733) (ReplayFast.packedGroup 6 0x7600f864b06a23eb476280210cfa3b041da801d01660f4483b808b0b7e004c008806d00d60d141178ad3027643e200ec351003e0644010867d062e3b04057864b02de126432e801d004e04040928725028218cc36540279d8a0ed40578fad017a009c1c68f7323c20d147f180171faa084c051401d8cfa007c0c8835100420c5c0b7865b0cba125c24c8ec1003a3b147d685790aee0b1c1da864b00aa06742fb855123c100761a88ec51f5a15dc163867d003e0644010831702de196c32e84991d820ed4057864b042a0e3404291e1003a01ec085845920e9042e0858f4880f7040410983770c160794253853b00f607a40548375020e09220b7cfad078e05ba09dc5770af2084c2a9854a80ab084c2a98555034100861a88ec51f5a007c8d8849b0bfa04ec8b6923500420e2c33e4021803e192c09d835122da3eb41ff800b0eaa0f4410a80b30d360d642fe849b09463b140c8910707ae089433e90fd062e15e40e7848b0042015424682e109bd04ee00f835103220c5c24d82fb0ba102ae055813b0d3200d409f82791b25076e59c863a83ab024c04a419f831a16b20c8c9bf06a10466294864b074241ca066c0b922b502b612c81df029604fc5ee4085845a08241194071816647a200fc135003e13ac0ff86770ce201c47d6831f010a26fc06680ad02321aa41168093085a01ca066c071010a007c27586770ce60c7c4df80cc82330bf425c8484819b046409a84b90ba219142428c03047a0d2c38181731b6902160388135003e02cc1ac83d109d619cc2af801f09d619dc25c4071803e13ac33b813500e212e4350407180e2007c27586710cee07fc09a80cd07a20212066c103019a1ab2042c01f09d619cc0424147845202d40ff91af072e1a5a066c4b90ccd01c600f84eb0ce604d419086b107a2007c27586730642435400f84eb0ce61a7a00fc01f00e202be372869a80e313a400f831d062e0c7c7628fad015e191c0ed807102160d6422c845706a602b43468147019a41242bc860f1e91033637b864701d6075400b8015019a196c56983c7068a122c17285d0828f1a3432383cd0cb63d22080c6190b3901c600f831f062e0c7405781db1d8a3eb40388191015a064c0888101209248142bc4101826a15dc25b835b078e43f424285d10202051c1ae4191803e02bc762831f062e0c7403883b503b63eb409a89bf096e43f42bc9049014501c60ed8ec51f5a04d44df807107b20f5c2de83970c8e446c2d48191203e3c8a0c8c35b0b7a04d42bb855f0cb60ee46c88027050a06440a3827c80e316f432381fb0c5a3c8c2e68561089a0314775819f00e20f6a0fdc1e1137e16f43238ec51f5a15dc05180ad03e201c4049416f85f61c9430941018b5e05ba051c1d50cd6182c0f2853b00f6129c080837501461e7c7c041e583d61b7c60085dd0dea12320edc6471d8a3eb405981930092076c83b808b0b7e004c008800f00d60e7c1178ad3232606fa0edc0b306b216f41cb81db0cbe43f42ef85e308c20f4c91841db872e16f41d480b306b20f443238ec51f5a061c32d824b078611340fd8d9103ca11440ed41e583ca0dbc7628d9101660d648ae8fad030e076c22a850f07f202cc0c980f31f5a04d40ea860b041d076e1f485c303aa076a107c07b094e02a47a341db8322083c1388276832316d41ad40af803e0c7418b80af026a26fc25c8479090a0ad42e840c586c20caa057c01f062e02cc1ac813509720f442af401f826a007c03f9109015d021609a8084815f1afc00f81350d4212c432e807f018a1bdc32386e7032202bc1ef83e300e6179c23041918dce0c5400f813500fe021637b809480cf12d42a7401f8d7e191c09a83d1003e0c4488481030cb6092c04a84570d1a076a00fc6e90d7e04d4081824b003e040c32d83d10c8e176419090f1012a114c22c84570d1a064200fc6bf026a1ba408184b70786196c12583d10c8e02f4042808700ce111c2258fe508860b1429a801f212e025418a875680cf1afc33b81350dd2040c25b80bd0786092c32e813b07a2191c185832100ce089c2e691ef0ae214fc1cd85030c6600d417546e98d7e19dc37b83d1026a0c2c04a46e78d7e19dc1a846cf862a025235fc4e90cf91ab603384ba847308e4374402180aa392471b8e1d1d0235a464d8e7b0136008213fc6ad1cad04ee13f813a8d5b37740a48cec8c23082c7de42718c2209c46aa82a51c5d03162f185ef0bd217c406246198c3205140a68cae8c332ee40a18bd88b5f16bc0a18145178d184613882a3054234fa2fac5f5029604fc5e445f597960514687458781c2037c02b9142813f027c3678d508aaf342c0a68c248a430c7407e443d816e10f2211c6170c46108a283c5210a0e2f9a290c13f02962f6213fc27f0292437a283c1451af90e162fa8460847308e437642b5870a0ad4308444f9c5e391411d8c90856b0ad422744b1a0fe01fa1dec3bd0641122e67b8e55074a161a242cc110dce369a23cce5519d6050c6d044238c3e260a1e2c37b07890e2e87e863d037e428482943799da2357a1b8c0690dca02221b7c36f06e23a341b98e8286ef12c42ab818e86df0dd41b742cf929a0b3c4c542fd85fa1ab435f42599bca1be46d2420f86b60b8412c820f0b162652175c90b128623ec49084790e0e23ca12cc2e11366083c30c84c91d7a)))) (q (q (ReplayFast.packedGroup 6 0xc4404782d5020a43fc321806902ce13d41ad40218216008405c831d0272164c02283330b4617cc29682331f5a2f3c0334139804202e48ae8054824f149c29488770cb221e2085c055004202e4293831d0b4617cc2c9852d22ba08cc14f806780a60042010c0b90042120425c84e50cf9008605c80212296015405c85a30b26440c117808f02160f042d18593045e149c02283332282019a085c05501720414080c0b921fe0402047c5a30b2608bc02283330a4e023a082c92514da10ea081c327161d04060f086c4819f17cc293852d019e0702042c3091ed50086010867c80ab015405c810280ab02e42f9810100aa02f48a580b90be6021414b8010820717cc18e81018526004202ac0b92282015205cc5110171038684a84ac819f021414940b98a2a02e2066c3fb045502e605c84ff019a02ee05d804e819b02e401340a383c2011419985270ae6028c4e840b989fe166405c83d11e2d0306293852920d102ee1b6830c81733c9418640b781562da205ac2a708060b7c4cd40ab808a149c5d08a91043a2caa051c045164214c45b540a18b46164c11780450666149c5b38b49173e2ca41f9860c812f085c10d8a78811f2c0c30d85b110ed02060e880450a4e0202046c0450a4e2a0459084b316d502265b184f116d1021e0208b07014229da042c0450666164c29681f9179d01c603883bb1625020e7d681bc81032c0c5858a77043a2c62034c069162501ee3488b1480ef12fc05e83c080e3041c0828b08806700cc0188ad680d32a340a58b6280ab173c8a3913e809f12d43894035809a011c202402fa24e294200ec00b0092037200cc5470fd50056026804b058d004e2cf85a50b2e16da008c0110026005429685290a4e17cc2d182db05aa44b400c81c122da45ac8d0805b00b215d41888371120e03040d4847d00aa2c6200cc0150b4617cc00882d5017a19cc33e4015802600742c38011002a00640e28103062e1caa00ec011002a00640e282868033005400980110cfa0c2476585bb2192016c0238057010602cc4b683bc802f0c2404a4015802601a4008864d002a3eb4059923522da184400b8003003a126c0cd83b722f209bc00c859a803b18f418b90c6803306fc1898756802f0044009801522da48d42e080b30c2218c402480690cfa0c247e780cf073a19c409c4015802600442608071000619dc003801522d6468402c912f0386005c24d917909d6482c4b6802f0ee61bfc16e812504ee16d401a804e802f01c40088013002a457c001916b00ae011c02d85bd06e2468433b865f011a177c2f18f3306920dec00b8156802b071403885bf0022082c33b8003002601a431e85e51f9e009418a822f03de0b7400a80c91e5a138c09940158b7e0044105822f1a6244bc31e85e30bbe085400980690c9a0f44053860b00ee15bc03d8087002a02341e28460802b01a47f28ad30032005459c801d0d0d01ee8979091036a0bfc372836f038e13cc6ea8155024a3a7c2c587d280ef1c441eb83b280e3004c008867d061219c40388adb024e45aa038cfcf0d4e033c00e8f0880ab052468184f51a11004e02a85f3002600442d182da80ab0154009801100e2044406d826f062e0b5a038c013038a1a8202ac0130022193403b8fad214a3afc0e780810cee0c2476582d705b206ec03d867104de165c7ea91e1094e01547ca8070810301dc0098011062e19f40e2872a80f702e41294077802601fa038c27111020a54416406d8a0e2b32035cd2f17a204f468b405583d6129a013d10f13c9007603b84a30265004e00880130be6168c00e82d4803f441458a401d838a0072009c013093600440138677003e3eb476280030af213ac8248f130692001c0c384c10cba00bc3bb868900aa47ac1f884fb05b9015624d84b6805f13f4334401f803e009c33b912f09fa01e2013d1410025007e18a801300220c24169864d0cfa007c32e81f0803f004c24d917900220c2433e80bb00060704275920b0ae2075c1698f130c9a025c89784b70b5619941d485bd072e078c2d483d707ba0f24017834900be0d940368eb7014e3d1c040401380260c7c00f8677203a0c5c27e85d0803f438c7d68011062e43bc80e867d0ce2007c0dd831d0ba23e5472a8e4719ee30446498e19074a086411e882a803f3f3c11685911e06425a00ec317002744bc07e40118022004c00e834101c1007600882510026033400e83150dee037c00781d4803b44bc009c011063e007c273801f0022004c00e8103004e15b48d54027803e0044009801d0c96093c113822304520c5418d867d1d8202f403581030cfa196c00983d109c60464240918d0ae214fc1cd80ab0ab6140a00ec011003e004c05a864b2362128c24d84a107fe2b6c848800b0192089c111831b003a139433881470a9614a448385710352188200ec64b0cfa02f487e863d0d2e177c1eb869d1672076c277401380fe126c07e4011803a009c0389109004e007400f864b00aa25b40088b1b011e02247de800f1f16040c76082fd0b9e0edc338819f06b5004600f84e7003a01b44b68055004e007c32581030cfa3b0432e865b017a022c8d785cd002600442229193220101b602f8061058101ae05b83d7235d015600e8311004e0ffc064801f09360f441fe4027803a442418e85211ed601fa00ec01f09ce0072010c6730641) (q (ReplayFast.packedGroup 6 0x1968e0812480c70564299860902d601aa00dc679002a12f403284d90826192c0378069057a006c031807700be0afc08e91c90aee0a3c14980c90a7211242a9807480ef3adc22f845d0aaa063c1d14063802a0004209826b00fe12b47ed806280df12f403284d9024a01bc00d8fbb04ee0bec1e580d71cc901be0928027097a158c179806f04ee132423983cb20163bd454188f880df0b0c1fa80d7093e01bc267401b88260fd4767812d21de127c00d833107020d7c7c38bdb064101c61fa849d093e01e2032c4ff0cf20194034803f1e5a01dc0384079802a3b3c096833b21de006c3178555066101de848915f1f820bfa01fc03f00fd01a6188833f0615019603280691e5a1a9c038c4cf00f205f40b58d2d194a05345e5406980ca12f424f812504ee0f2c06b84cf2122457c034830a80df42448af8069831e0bfc2e68f0280cf13841e8804480cb12f403f8f2500830e8483683eb05a210642cf804080c7063c0fb406180c2018c0bb816b02fe313a031c06102ba36340b98c7680c3018403181751b01018e0af816918a901860ae8df080ab29ac5198a14809f01bc1688040808b053c60d403f9e4a00fc08440418232181a01fc0ef239603c2018c0cb055100be2658fde804f17ec36a40218c3a0df200fc267074d006633084fc802b006400f80af002900660108b93002a011401183330be6149c00c83cf22962e7c02789bf22ae09cc01f8ae7006203d418c80a122062d4a00cc02117260054022802300322e7c02789bf22ae09cc01f8ae7006203d401340198042007c00a84d70032456c567401980420064547814d16cd009e18e8b52803f008402283330b26452c5cf801f2172008400c8a8f004e008400a90f715fe05145b3402780422e4c00a8045159e108402a83ab0a3a2e3200fc51b002900660108015068648d45678aff028600845b340158032012402680270912005200cc021162a010400c8027008a0ccc24086e51fca10bc017806307121b2400f402f808a008429b8b9f06e6008c294852d01e6045408d810f159e2d4c57380bf03da065415280e6803f009c01086e5162a007c0d58060803301141998021005e0f3c00c8b15172603042108acf21fe01860108690805f00640328021004e14a42938019005e446458a8b9309e22e741e980450bce17c403084690842162c19c8acf242228a2030c0c10033452c0108b9e802b080400a803d007600e40108529173e2cec5c2847b0031009e013851700c10196294852713a219644ea40618042009c58a8505173a200c06a816515cd015629385291379007e01086672122007a013c04f004e00842f886b2809f14a42938571004201145c98b9f159e1084060402780422d9c58a807b0296150c54740218172009c0108049008e064a013c0210172009c00a803d007600e42f385f10a4e14a419184870d861fd43f287e70fd6159449886d6804f008400480271c9e0084027803389363d9a013c021006e0192010c027063e452c0138021006602f41fd8071078202dc1fd8081062a05ac022852716ea2a14591821d16b100ce013802101720152013c0270172019c0888eef006602f40338593229602e402283330a5a01847d68bce80c317cc2d18067006602e401080bd004e04448a58357062e0b5433b8265063a01842f380b70146014c07480b480cf00cc05e8071078201a48a58027004202e402283330b2614b403b8067179e017484a804e80cf011419985270a9e190c0448067126101de21d8b191526052c5b5407180d2452c0138021017244d421d8b1916d604140a590ff152501a601380210172179c2f8848122b20dfc8ab846480c3009c01085a10be20382019c027017200cc0888eef004e00cc0348021017216842f885f30a4e14b40f084bb095a3eb480e868f037a0c74029403380d2021c01380210172011401183330bce16842f885a30be617b429385930a5214b42f0914b046601dc8818bcf03823bcc03081d904e64564038915708be00cc197808306ce1aec34186a3017606941a3836d0205020e022802317422d5415d8b9680ef01a42d185930466452c01380210172179c2cc85f30a4e023c32180b7011a025c43b80830cea0c24188841100a641fc03b4083817219f203bc045126213c432740698172009c2f985e10be200842f390ff076212e2013c027063e009c01080b90a4e01a405e80772296033c321808d012e02ac2f980bd019e0a5c18e8677120e0994266883880ef02f42f985270a5a45b418e82930382241c8a581a916d62b440a18b0080d3009c01080b90bce1664368867c80ab179c2cc8b9b0cf9009e0138021227202e403b402180420c7c041802100aa02e42d185f30a4e14b400880cd00a6418c027806905aa3daa034c08500d1033618d80208107008405c85f30022020c05e80cc810702e40088055004217cc293852d0202013c831822a80ab008405c85f30a4e14b4008802720c60a5a010c0b90022008405e80b900aa0c742f985270a5a020c0294067812e049a02ac0210172015403380bd078219dc027806987a609342f385f109364844275406781720154010914b017a019c8ac81150356016c1c3804e80cf02f402283330cee019c034810500221c2487f836d04e61a4c0f0857308fa273a034cb190e5a2c22033c0450666168c2f985272206) (ReplayFast.packedGroup 6 0x8e00a801d00e6009c023804b07ae00d40328252802b007432680270092011c025804d008a45142eb86110b8200540268049008e012c02285d7003a45142e09181075201cc0c98027005a002c0048037007200342b7819b223a025c04a8291047e3ff401d849306d20c4406d8d3103ba008c19280a70a5e09b2019c033004d011603980470092064c005804500e6011c01380490326002c7b3849b01ba03f200ec049008e01cc0c9800b001204c400e808b008900760058009026201240238073032600dc01c801d012900ee024804700e6064c01b8039014200ec09f815a803b009c33980730092013433e801106223f14275801d09120264149401587ae0052039c02709fe01cc0058009006e00e4047813303cd023e26d802680e71424013c073004e18540248047006e00e40c98109003a02b41f084ce80e7009c30a803d008e0024039808b003a14742674027807a00e4055845d0fde00f40478615015600e4013851305963a2421b8d6e804f02ac01e80370072009c2c18431086605a4621408f807a00e4055845d011e02bc26a84cb101102be3f284cd0fed02b601c803706d502ae023803d001202ac0398049009a1222055c047007a00dc02681af032d00ee01d803700720284688816118a1028601d803700720282052c60309ed028e76a86628143349c631816d1af1026601e80390bd60e1204bc03d006e00e408940938c4a06ca02bc0930516412477885ef0b9a015c02a86ab07c901562f785e32092472424183970b720152049d0491e4607d431685cd0ac23dc423f904708020f9411b8595051607bc2f18544811f00dc01e861502a600d2046c0d709862692044c5c90871021e06c8cd480ab173479180551e3e407a042c2f90c46107c38e84910b1a161437184148107134c0c04081a0a2294a03fc4950e1501f62d98f790d6e087a03dd0fd05ce0aba03cc0130a3d01de20584c50a0101ce04981b0807f01cc01f40758c0a48a4144407389a6135450c406f912a1524469405d86c23ed420b83e70b2a015c02e406b83fa2452034c61d12e501860308124802719ec00940678d9a09da009c5110025005600a843c80cb00547904063802a461202fc0150675017600a807280ab00542d440138cf2004a00dc2770e820492009c013003601742578a448037006c02e80550026149422d84230b4e283a02ec01b002612bc02f8053002612bc02a801b00be01f4754875f1d361494076906f11a1014e0358124804b07f442d401b94d2004c2578a4700260154029805d0ebe3cc40918a11233e0e541c9857f0eca1bac108840b0dfe1d9c39a84af14920ea4292801b024a20945318391128240e4213842b04b609d412e84710679006e292805300ba28443b286eb04221d9c39f84af09da04942648a63104a0094474827704d221fc7b181cb05e2159c2b48dc3003638ca012c01504ce3c840128fbf1ffa0cfc18a85430719017680a8ef91fe221fc393820d1281015600984af00aa018c5228123145e01742c2873280c7017c09289f31f1a286202fc06d024901565238125142228c43a0898a80a717ec3028a12809f0bdc4d440138cf2004a00dc18b0311004e27f801b002612f40278fe307ce41b4792841b1f4e017c022c0dd00fd006e009801b09fe3f8c25e83f5025a0114029845d00ea03aa029c4bd07ea1274161806f141e035c49f8065066d011625e812f1fc6455c03491b3212a09cc02b82830126424456e80271876026407c82ab01ea18cc414403f948e1344518401b8026011427f801b097a013c75a803e809f3f8c8d8834500b6176a00dd157097a3f8c027810900d211741968f2504d6018c1798311015a006c7be82f105d217d4340805510a2212421986f0809f46c484a805f068901160098333058612f47f184ff07ea127402980d7024a3fac03b806708ba3adc02b810d04ee424419f8305009e0112033cfeb0586035c1fa812d00de03c413b804f060a019a03bca1113ba3e5c3b286eb0d8e0d54518845d1d6e043413b833f0852250203ac0570bb501c62cb82d480df00547f18267067618bc14b829315ba07bc1888fff0ab9014e7f1915700d246cc84a827304ce017c02b80531f1e0d348488add0732026401380f918760aac0fe82f10c661e1c07a406d89a6185c786405580aa0bc42fc406b8ca6291a02ec12309a611da020c0e51e5a34ea00dc04100dd004e00d801309fe0172030c95f0796265202ec12522ae018484a91b300ae3e3c02e4061821202941e88063062202b4319806c80bb30ec1558633004f009c8dc816902ca311a013cfd71bf5006e00984bd024a19e4013801b099211cc7f5861704ee0bec1e580d7204a2642013c4bd0cf2049401384ff04ee0f2c06b804f099e3c943538060809f09dc80582f3062209fc0218901127e40944a0401b84ce08c414981f9062200946fb90ef0b2e2f3a009c4bd003613fc00991570826117c22e862d070215dc750805d2129004e33c8012808305c40af81651a29004e00a801b09fe12f4034806b0082030c00991b1009e04c2020c01500d20004325826b1c7601042f48df3051a017c02e8057239215dc038853900a501c600a85cd0c9601ca037cda923ae04f4609406b802a000432583f504ce0a0c038849d212a127c2fb91c90c5e14e42a883d480d3037c897841b20d9))) (q (q (ReplayFast.packedGroup 6 0xa4091803f00020b0c01b8135007618ac27487790039008e33c803b00460c1401f40238cf200ec013841d0ee23c6c00a8029024640bc0114027802a00a426984c7007619e40234015800200540138001099a011401d40278002138c01e80011d6a047c025803b08260a2c013861f207e1ddc35287750e7e0c1c0268277001e024c023834f031a060c04883e707e24022025c001008b012c7aa4015801e011a000c03f008a015401d8679008e132c00a802b0002049200ac055007619e40238045002a139c014840d00a21c5200ac055002a00ea02ac045024a00f426a8627207e1dcc072870d200a008a000c27704be0b0c022846d00aa0004014812104be03943138057087e0d3c01e8207048602440c2405785ee1c2c7588d830079015617b84cb081a0544095807e80970494184804a8083001c80c403989ce005201ac3090023001c0089018802b118c003c67905ba001c01a8038800f0054003846d08d2258201cc007099617ac315866d0cde39f416b8fed1ae2058c0bc8dfb21c6327a01ac62b0c71005633683090bd60054003862b05ae3fb401c831f063a3eb48b690e3099600d201cc4cb031a010200ac3091f9d001e31585eb06123f3c43286290c5628ac2918055024a17ec84087650d8e1d9c39f86b505e216cc184863f0c5218ac2f485eb0bbe25a446582030b8e024c8bd8f630b1e0d3c5138563071e015c0d186d900723abc03e8915138e091415b81cd000e19b400a405780e2150202ac62b1fe900d687781cf00aa399472583ef006a086c421405580aa015c6b08d4b1a8a354c10d82a11085015e0bc8c8b191e325410d82a3108501565ea8179175d00667e48a268003000400c405180020202026c00111c5012e00084728093000406340478002294a022c001145d00fe0008988807b0004473403b800229a2015c001136d00a60008a44804f00045304023941e000633d800080431b8407284cb0242063485940198a7a29a2007c0091d71003632a86570ba617542c080290599001e11c844e800719f4000c0270002049400382c30006008c00882dd001a047c13b80d70cc206348b983050ee61ddc37f86890d4a008427c81810c66119c237905501c6281420980c51f123a92000c007024a009c161802305ba09dc00c80d720b21ddc344818d000213e42e4846f117d000601182dd00020b0c06b8007024a41643bb86a50d121dd439f82670cc206341d690e509f2119c00781c513d200347ed811f1d4a0604071845d007622fa007c023000e19848b78317001d009e003812505ba009c015803d007e25340228695133d0116003866112f2429c09280070b8a0a6201fc1b9000d00f60928007044209da013c00705ba049401e858b007e009c03782ad06062522013c661004e0b3a01fc5ff0c2e00fc2058077083e109438291ce807f1984029403d800e00ae3308060800f19dc00384c8803b0634220401781ae00fa00acf8f0162016c1b1400f9d720072005c00f07a22f4c6af800b029a32aa005c00b001e0f445e98d5f21ee052c69c400f801600540158017001e0ff2015c015063e0ff200ac315002e00541bc802a802b0054005812d01bd005600a833f061e0de469c40159a92002c18b8d39025e04b400a81fd04e60854624809b007a011403186ef03de1c8c6a18d5101ee08ec02885191aea18cc0d58d6e808b002c4ce9090807b12ac6af402b862e34e200bc00b025e357c00b90f7212600f465540179a72002c2528d5e801f357c10a8d491892026c87b8cab1ad208f402380b3246a003c2e0831d1aa203fc13d81e9048e1af43698ee5005606640e78fad0e6219ec357400fa1ee32ac0238d691f7e46c4022800f01a2005c08b8fbf026a48d431884dd05f5011e01e8d5e808b357c1ff803d829a2f4a01dc34f012500e630081ac806f131404240138a16004a015c09f005500d660d8ba902f62f42015ce37013e35a41528e588027144c0094023800e00dc33d82dd00560efc0118eff117e00440c683070409008e01b80070cf60b7409283a9004500ae01b867b0752001c0928039004700d423785ff0c2e00ac3fe87fb11a217240118662805711bc2ff86170c82102c21a802b00ee0294449825505661c043a89067084e08d406980d905261eca01cd17f13e63bfc09181250c2e15ec33187711e3622fc3eb87d307521ccc24789e9080e174c01c90491412185c33187770d4a1a240c681c5060e020c75e84fb030603ec23a809d1e8e07642b481c903a638f201cc1250c2e15ec33187770d4a1a243b986ff0eea1cfc45f87d70fa6158c31b8635020e11d40c681c5060e13ec0c1828b013a3d1c7bb8a08806f19ec8bf8037096e01ec00380350072001c01a84b7006e45fc03d90c91f0600442ab8e70807312dc18b80110d8244bc19a4037a2fe16fc105867b096e18f414385e5235a3f3c569831500b21d7201ac4d3099a28d2019c08d133d00b606b89a4803f172c324862d09d20d8400f828b082e015402e40278bfe188c3208435053600aa011d0e50ee61b6c051401f86c2015a004c4ff0a221454286800900f1004e0048012803b0024277401780120fb200ac009003d003600483f480170ebc004c049008e00f40058009006e00e40398193003a00340c28133002d0036024804700e6064c01b8039002a008c00680330d9d) (ReplayFast.packedGroup 5 0x3b642ac82c9026e0bcc33c8f551441003e00082e9001d004e00184d1098e19e44d5856b1441003e007800105e20bbc002885b0016004c4a086790069004e00580051f662842007c0051329002e13b8623060a000c269868b000100260028a108007001400480030cf20182001c00513e60b0c06b8009000627a400081250bf609dc33c8a1101ca0c1482287730ee23d3c34280691ede24244e084af0062002a004c001000a27f400189e904ee003c4ca82f70011003e002800313d227f409284cb001e1da434483ac80130084464400380060022007c00500023fc47e4908112120094502400384ee004c00780028027003c2728013023e0122009c0011fd643440028995117e0bd41038280801327cc002c00509da000c092854d002a004c3158009000a13b42c5801709ca22a43bc801f136609dc0e5818d1bf63f9c6e5401780120014276858b0252269200ac009000a131c2a6802c8027002400280130a9a00ca009c00904ee001430e81b7133e03940c686f2801309dc00284ed0b160c247aa84810082071473d83011196000400284ed0b160c247aa84810082071473d8301098200e4017870b0ca22342002c005002a002413b86950249001600a800500260b0c00b8009081e006a009c0150012000413b82b11152004c103801500120c1c0d38000802700540048005002e004c4cf903d0ee21a1400c401b800a00660008605202a219400c8ff100d5004e00a8009060e02243b9870d00ce0492004c009148e001400d8a308013001451883290026007413b803101ca0024005401d9282001451884090652000417780d9024a11ac03a89dd095e1b7467b4013800a28c400089b9009e09da002c329001e005400280530652003c0028015148e000413b801310da082c8bf88d12416075c51e81cb003a07f4092838314750076000891f053a0bbc043401384ee0ca40078015148e0c14000905f0ebe3a6c092858911a1001600a80050002049403684c8800b102c194800f04ee00540008125201600742698123000a2504177825700860b8c2be84a8800b0054194800f003a134c0918821104a102c00082770c0a18fc13388e922fe0c040f9920b14c6148c2e381cb004621fc2d9905f05e2080c15c87670eca1d7c0028e350d721cfc1fb826107260e5400982411ec6098c33f8e3301521bec8e94023800207f47fe8a5d0e4e0a0c8bd856503461cec387852a803b102c00082771d4e048c176902f10fe1c6c38c873f0d8e45fc474920b0852298c4a0917b03fa297200ac6790651000600a801d00763d54000401d8cc2008c0014015804600540158309000500560118047002a)) (q (ReplayFast.packedGroup 1 0x2409290650ebe3cc41618013061219e400380030246123c203805f002100260028009001a2652004c00b00110036001812b001e0004006875f1e62) (ReplayFast.packedGroup 0 0x160014508800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23697 : (runProg 6 (evenMask 217) (s23697,get4 s23697 0) p23697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h56 h64 h78 h79 h87 h91 h94 h96 h103 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23697 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4657 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z5772 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2061 103),Z6820,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2950 57),(R Z7484 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z251,(R (R Z5193 u87 87) u91 91),Z251,Z251⟩,⟨Z1310,(R Z5990 u94 94),Z1310,Z1310⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6967 u46 46),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3321,(R Z7792 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5359 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1570 15),Z6286,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2484,(R Z7148 u46 46),Z2484,Z2484⟩,Z3707⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5499 u56 56) u91 91) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1854 68),Z6622,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z7298,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4717 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R (R Z5798 u56 56) u120 120),Z1101,Z1101⟩,⟨Z2151,(R Z6870 u46 46),Z2151,Z2151⟩,⟨(R u57 Z3011 57),(R Z7568 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5221 u87 87) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1346,Z6054,Z1346,Z1346⟩,⟨Z2334,(R Z7031 u46 46),Z2334,Z2334⟩,Z3456⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5394 u124 124),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6362 u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7184 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3753⟩,⟨⟨(R u65 Z854 65),Z5557,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6702,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2747 117),(R Z7349 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R (R Z4238 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5088 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,Z5830,Z1151,Z1151⟩,⟨Z2215,Z6909,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7635,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6126,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2401,Z7074,Z2401,Z2401⟩,Z3559⟩,⟨⟨(R u14 Z657 14),(R (R Z5414 u56 56) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1741,Z6462,Z1741,Z1741⟩,⟨Z2608,Z7218,Z2608,Z2608⟩,Z3806⟩,⟨⟨Z915,(R (R (R Z5668 u56 56) u106 106) u120 120),Z915,Z915⟩,⟨Z1967,Z6742,Z1967,Z1967⟩,⟨(R u117 Z2789 117),Z7412,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5158,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1250 57),(R (R Z5864 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,Z6929,Z2239,Z2239⟩,⟨Z3211,(R Z7735 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5303 u56 56) u87 87) u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u14 Z1506 14),Z6206,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u103 Z2435 103),Z7109,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3595⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1808 103),(R Z6549 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2665,(R Z7254 u94 94),Z2665,Z2665⟩,Z3874⟩,⟨⟨(R u4 Z980 4),(R Z5753 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2022 103),Z6777,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2932 121),(R Z7444 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5779 u56 56) u106 106) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),Z6831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),(R Z7502 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z5206 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1316,Z6002,Z1316,Z1316⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6978 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3337,(R Z7823 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5378 u56 56) u106 106) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),Z6306,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2490 128),Z7165,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3716⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R (R Z5504 u56 56) u91 91) u120 120),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1862 68),Z6646,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z7302,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4721 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R Z5804 u124 124),Z1118,Z1118⟩,⟨Z2160,Z6889,Z2160,Z2160⟩,⟨(R u121 Z3036 121),Z7579,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1355,Z6074,Z1355,Z1355⟩,⟨Z2345,(R Z7043 u94 94),Z2345,Z2345⟩,Z3488⟩,⟨⟨(R u15 Z614 15),(R (R Z5399 u56 56) u120 120),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u65 Z1689 65),(R Z6386 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7190,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3760⟩,⟨⟨Z885,Z5564,Z885,Z885⟩,⟨Z1924,Z6722,Z1924,Z1924⟩,⟨(R u117 Z2752 117),(R Z7359 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4251 u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5106,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1205 u56 56),Z5837,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2221,(R Z6913 u46 46),Z2221,Z2221⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7656 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5278 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,Z6146,Z1470,Z1470⟩,⟨Z2407,Z7080,Z2407,Z2407⟩,Z3570⟩,⟨⟨(R u14 Z664 14),(R Z5423 u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1762 u106 106),(R Z6478 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,(R Z7234 u46 46),Z2634,Z2634⟩,Z3835⟩,⟨⟨Z924,Z5678,Z924,Z924⟩,⟨Z1972,Z6748,Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R Z7419 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5164,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R (R Z5871 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R Z6936 u94 94),Z2243,Z2243⟩,⟨(R Z3235 u64 64),(R (R Z7744 u46 46) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z523,(R (R (R Z5309 u56 56) u87 87) u120 120),Z523,Z523⟩,⟨(R u14 Z1510 14),Z6222,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u103 Z2444 103),Z7122,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3632⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1825 4),(R Z6558 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2675,(R Z7261 u46 46),Z2675,Z2675⟩,Z3878⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5757 u56 56) u106 106) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2026 103),(R Z6783 u94 94),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2937 121),(R Z7450 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4680 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5785 u56 56) u106 106) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),(R (R Z6844 u46 46) u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2979 121),Z7516,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z281,(R (R (R Z5212 u87 87) u91 91) u106 106),Z281,Z281⟩,⟨(R Z1336 u94 94),Z6018,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2319 u46 46),(R Z6992 u94 94),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,(R Z7838 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z583 68),Z5382,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6326,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2494 128),Z7175,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3725⟩,⟨⟨(R u14 Z773 14),(R (R Z5528 u56 56) u120 120),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u53 Z1879 53),Z6666,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z7310 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4199 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5064 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R (R Z5813 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2194,(R Z6897 u46 46),Z2194,Z2194⟩,⟨Z3067,(R Z7590 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u68 Z367 68),(R Z5249 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1367,Z6090,Z1367,Z1367⟩,⟨Z2377,(R Z7058 u94 94),Z2377,Z2377⟩,Z3505⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5403,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1706,Z6406,Z1706,Z1706⟩,⟨Z2576,Z7194,Z2576,Z2576⟩,Z3776⟩,⟨⟨Z897,(R (R Z5573 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1950 u46 46),Z6732,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7366 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5112 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2226,Z6919,Z2226,Z2226⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7688 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5288 u56 56) u87 87) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z6162,Z1485,Z1485⟩,⟨(R u15 Z2414 15),Z7089,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3581⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z5429 u91 91),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1787 u39 39),Z6514,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2644,(R Z7244 u46 46),Z2644,Z2644⟩,Z3858⟩,⟨⟨(R Z966 u87 87),(R (R Z5694 u56 56) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1976,Z6755,Z1976,Z1976⟩,⟨(R u57 Z2914 57),Z7428,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5174 u56 56) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1282 u91 91),Z5958,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2256,Z6940,Z2256,Z2256⟩,⟨(R u128 Z3245 128),(R (R Z7763 u46 46) u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z5323 u56 56) u91 91) u120 120),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u14 Z1520 14),Z6246,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2461,(R Z7129 u94 94),Z2461,Z2461⟩,Z3644⟩,⟨⟨(R u15 Z718 15),(R Z5486 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1833 4),Z6582,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7284,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3882⟩,⟨⟨(R u68 Z1002 68),(R Z5763 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R Z6789 u46 46),Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z7458,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4609 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4710 u56 56) u120 120) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5792 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z6852 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3001 57),(R (R Z7527 u46 46) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5217 u87 87) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1340 u94 94),Z6038,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2323,Z7004,Z2323,Z2323⟩,Z3375⟩,⟨⟨(R u68 Z590 68),Z5389,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),Z6342,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2498,Z7180,Z2498,Z2498⟩,Z3737⟩,⟨⟨(R u65 Z840 65),(R Z5549 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z6682,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),(R Z7333 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5081,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z5821,Z1134,Z1134⟩,⟨Z2210,Z6905,Z2210,Z2210⟩,⟨(R Z3075 u64 64),Z7602,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5269 u87 87) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),Z6110,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7070,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3540⟩,⟨⟨(R Z651 u79 79),(R (R Z5408 u56 56) u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1729,Z6430,Z1729,Z1729⟩,⟨Z2599,(R Z7198 u46 46),Z2599,Z2599⟩,Z3784⟩,⟨⟨Z908,(R (R Z5583 u56 56) u120 120),Z908,Z908⟩,⟨Z1961,Z6737,Z1961,Z1961⟩,⟨(R u117 Z2785 117),(R Z7392 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R (R Z4354 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5148 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,Z6925,Z2234,Z2234⟩,⟨(R Z3183 u46 46),(R Z7701 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z5295 u87 87) u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1497 u94 94),Z6186,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2428,Z7099,Z2428,Z2428⟩,Z3589⟩,⟨⟨(R u15 Z706 15),(R Z5453 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1796 103),(R Z6534 u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2660,(R Z7250 u94 94),Z2660,Z2660⟩,Z3863⟩,⟨⟨Z970,(R (R (R Z5702 u56 56) u120 120) u124 124),Z970,Z970⟩,⟨(R u103 Z2012 103),Z6768,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2922 57),(R Z7434 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z4576 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨Z228,(R (R Z5183 u56 56) u120 120),Z228,Z228⟩,⟨Z1299,Z5974,Z1299,Z1299⟩,⟨Z2264,Z6944,Z2264,Z2264⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7785,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5336 u56 56) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,Z6266,Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7134 u94 94),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u15 Z722 15),(R Z5492 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1838 4),Z6606,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7294,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3886⟩,⟨⟨(R u68 Z1010 68),(R Z5768 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2054 u39 39) u56 56),Z6800,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2946,(R Z7479 u46 46),Z2946,Z2946⟩,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4659 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z5773 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2065 103),(R Z6825 u46 46),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2951 57),Z7486,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z258,(R Z5194 u87 87),Z258,Z258⟩,⟨Z1311,Z5993,Z1311,Z1311⟩,⟨(R Z2290 u106 106),(R Z6972 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3323,Z7803,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z563 4),(R Z5373 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1571,Z6294,Z1571,Z1571⟩,⟨Z2485,Z7161,Z2485,Z2485⟩,Z3708⟩,⟨⟨(R u15 Z729 15),(R (R Z5500 u91 91) u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1857 68),Z6634,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),Z7299,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4718 u56 56) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,Z5800,Z1105,Z1105⟩,⟨(R Z2157 u46 46),(R Z6874 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3012 57),(R Z7574 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z5226 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1347,Z6058,Z1347,Z1347⟩,⟨Z2336,Z7034,Z2336,Z2336⟩,Z3462⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5396,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1659,Z6366,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7185,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3756⟩,⟨⟨Z864,Z5559,Z864,Z864⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6716,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2748 117),(R Z7353 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R (R Z4240 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5098 u56 56) u91 91) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1155,Z1155⟩,⟨Z2216,Z6910,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7641,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5275 u87 87) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z6130 u94 94),Z1447,Z1447⟩,⟨Z2402,Z7076,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R u14 Z658 14),(R Z5416 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1744,Z6466,Z1744,Z1744⟩,⟨Z2610,(R Z7223 u46 46),Z2610,Z2610⟩,Z3823⟩,⟨⟨Z916,(R (R Z5669 u106 106) u124 124),Z916,Z916⟩,⟨Z1968,(R Z6744 u46 46),Z1968,Z1968⟩,⟨Z2806,(R Z7413 u94 94),Z2806,Z2806⟩,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5159,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1251 57),(R (R Z5865 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2240,Z6933,Z2240,Z2240⟩,⟨(R Z3232 u64 64),(R (R Z7737 u46 46) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,(R Z5305 u87 87),Z493,Z493⟩,⟨Z1507,Z6210,Z1507,Z1507⟩,⟨(R u103 Z2438 103),(R Z7114 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3596⟩,⟨⟨(R u15 Z711 15),(R (R Z5471 u91 91) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1815,(R Z6550 u94 94),Z1815,Z1815⟩,⟨Z2666,(R Z7255 u94 94),Z2666,Z2666⟩,Z3875⟩,⟨⟨(R u4 Z982 4),(R Z5754 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2023 103),Z6780,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2933 121),(R Z7447 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R Z5781 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2089 57),(R Z6839 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),Z7510,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z5207 u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1328,Z6006,Z1328,Z1328⟩,⟨Z2295,Z6979,Z2295,Z2295⟩,⟨Z3341,(R Z7833 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5379 u106 106) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z6310 u94 94),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2491,(R Z7167 u46 46),Z2491,Z2491⟩,Z3718⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R (R Z5505 u56 56) u91 91) u120 120),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1863 68),Z6654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),(R Z7303 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z4194 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5057 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R (R Z5807 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z2161 u46 46),(R Z6891 u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7584 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5232 u87 87) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,Z6078,Z1358,Z1358⟩,⟨Z2346,(R Z7049 u46 46),Z2346,Z2346⟩,Z3489⟩,⟨⟨(R u15 Z615 15),(R Z5400 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1692 65),Z6390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7191,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3762⟩,⟨⟨Z888,(R (R Z5568 u56 56) u120 120),Z888,Z888⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨Z2753,(R Z7360 u94 94),Z2753,Z2753⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5107,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5839 u56 56) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2222,Z6914,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7657,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5281 u56 56) u87 87) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,Z6150,Z1471,Z1471⟩,⟨(R u15 Z2408 15),Z7083,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3572⟩,⟨⟨(R u14 Z666 14),(R Z5424 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1763 u106 106),Z6486,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z7235,Z2635,Z2635⟩,Z3837⟩,⟨⟨Z935,(R (R Z5683 u56 56) u120 120),Z935,Z935⟩,⟨Z1973,Z6749,Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z7420,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5165,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R Z5872 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z6937,Z2245,Z2245⟩,⟨Z3237,(R (R Z7750 u46 46) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5311 u87 87) u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u14 Z1517 14),Z6226,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2450 u79 79),(R Z7124 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3633⟩,⟨⟨(R u15 Z715 15),(R Z5480 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1827 4),(R Z6562 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z7262,Z2680,Z2680⟩,Z3879⟩,⟨⟨(R u4 Z989 4),(R (R Z5758 u106 106) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2027 103),Z6784,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2938 121),(R Z7451 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4693 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u87 87),(R (R Z5787 u106 106) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2121 121),(R Z6845 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),Z7520,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5213 u87 87) u91 91),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1337 u94 94),Z6022,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2320 u46 46),(R (R Z6997 u46 46) u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,(R Z7843 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z586 68),Z5383,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1640 96),Z6330,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2495,Z7176,Z2495,Z2495⟩,Z3729⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5544 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 Z1888 53),(R Z6674 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),Z7315,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5068 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1126 u94 94),Z5816,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z6901,Z2196,Z2196⟩,⟨Z3072,(R Z7591 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z371 68),(R Z5253 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z6094,Z1394,Z1394⟩,⟨Z2382,(R Z7064 u46 46),Z2382,Z2382⟩,Z3530⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5404 u56 56) u120 120),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1712,(R Z6410 u94 94),Z1712,Z1712⟩,⟨Z2581,Z7195,Z2581,Z2581⟩,Z3778⟩,⟨⟨Z899,(R (R Z5577 u56 56) u120 120),Z899,Z899⟩,⟨Z1954,Z6733,Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z7367,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5113,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5848 u56 56) u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2228,Z6920,Z2228,Z2228⟩,⟨(R Z3180 u64 64),(R Z7691 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z440,(R (R Z5289 u87 87) u124 124),Z440,Z440⟩,⟨Z1487,Z6170,Z1487,Z1487⟩,⟨(R u15 Z2417 15),Z7095,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3583⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5430 u91 91),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1788 u39 39),(R Z6518 u46 46),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2645,Z7245,Z2645,Z2645⟩,Z3859⟩,⟨⟨(R Z967 u91 91),Z5697,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2008 103),(R Z6760 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2917 57),Z7429,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4573 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5176,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1288,Z5962,Z1288,Z1288⟩,⟨Z2258,Z6941,Z2258,Z2258⟩,⟨(R u128 Z3247 128),(R (R Z7764 u46 46) u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z546,(R (R Z5324 u91 91) u124 124),Z546,Z546⟩,⟨Z1553,Z6250,Z1553,Z1553⟩,⟨Z2463,(R Z7131 u94 94),Z2463,Z2463⟩,Z3645⟩,⟨⟨(R u15 Z719 15),(R Z5489 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1834 4),(R Z6585 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7287 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3883⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5764 u56 56) u106 106) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6790,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u121 Z2943 121),Z7474,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4610 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,Z5794,Z1090,Z1090⟩,⟨(R u121 Z2128 121),Z6853,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3002 57),Z7533,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z5218 u56 56) u87 87) u91 91) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1342,Z6042,Z1342,Z1342⟩,⟨Z2325,(R Z7005 u46 46),Z2325,Z2325⟩,Z3422⟩,⟨⟨(R u68 Z592 68),Z5390,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6350,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2499 128),Z7181,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3738⟩,⟨⟨(R u65 Z843 65),Z5551,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z6689 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2743 117),Z7334,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5084 u56 56) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5824 u56 56) u120 120),Z1135,Z1135⟩,⟨Z2212,Z6906,Z2212,Z2212⟩,⟨Z3076,(R Z7623 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5270 u87 87) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1420 u32 32),Z6114,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2398 u78 78),Z7071,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3546⟩,⟨⟨(R u14 Z653 14),Z5411,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1734,(R Z6434 u46 46),Z1734,Z1734⟩,⟨Z2600,Z7199,Z2600,Z2600⟩,Z3786⟩,⟨⟨Z911,(R Z5585 u124 124),Z911,Z911⟩,⟨Z1963,(R Z6738 u94 94),Z1963,Z1963⟩,⟨(R u117 Z2786 117),Z7395,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5153 u56 56) u106 106) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1244 57),(R (R Z5858 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2236,Z6926,Z2236,Z2236⟩,⟨(R u128 Z3196 128),Z7702,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z5296 u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1498 u94 94),(R Z6194 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2429 103),Z7104,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3591⟩,⟨⟨(R u15 Z707 15),(R (R Z5465 u91 91) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1802 103),(R Z6538 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2661,(R Z7251 u94 94),Z2661,Z2661⟩,Z3866⟩,⟨⟨(R u4 Z973 4),(R (R Z5703 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2018 103),(R Z6769 u94 94),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2928 57),Z7436,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u14 Z242 14),(R (R (R Z5187 u56 56) u120 120) u124 124),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1300,Z5978,Z1300,Z1300⟩,⟨Z2267,(R Z6961 u94 94),Z2267,Z2267⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7787 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5337 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1567 15),Z6270,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7135 u94 94),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R u15 Z723 15),(R Z5493 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1848 68),Z6610,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z7295,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4122 u87 87)⟩,⟨⟨(R u68 Z1012 68),(R Z5769 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6808 u94 94),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z2947 57),Z7480,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4633 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4660 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5775 u56 56) u106 106) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2082 u120 120),(R Z6829 u94 94),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2952 57),Z7499,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z264,(R (R Z5198 u87 87) u106 106),Z264,Z264⟩,⟨Z1312,Z5994,Z1312,Z1312⟩,⟨(R (R Z2291 u106 106) u124 124),Z6973,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3331,Z7806,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),(R Z5375 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1572 15),Z6298,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u128 Z2486 128),(R Z7163 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3710⟩,⟨⟨(R u15 Z731 15),(R Z5502 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1859 68),(R Z6638 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z7300,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4719 u56 56) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z5802,Z1108,Z1108⟩,⟨(R Z2158 u46 46),(R Z6878 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3014 57),Z7576,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5227 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,(R Z6062 u94 94),Z1349,Z1349⟩,⟨Z2342,Z7038,Z2342,Z2342⟩,Z3465⟩,⟨⟨(R u14 Z609 14),Z5397,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1663 1),Z6370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7186,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3758⟩,⟨⟨Z877,(R (R Z5562 u56 56) u120 120),Z877,Z877⟩,⟨(R u117 Z1914 117),Z6718,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),(R Z7357 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z4242 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5101 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z5833 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2217,Z6911,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7643 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5276 u87 87) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z6138,Z1450,Z1450⟩,⟨Z2404,(R Z7078 u46 46),Z2404,Z2404⟩,Z3564⟩,⟨⟨(R u14 Z660 14),(R (R Z5421 u91 91) u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1760 u106 106),Z6470,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,Z7224,Z2611,Z2611⟩,Z3830⟩,⟨⟨Z919,Z5675,Z919,Z919⟩,⟨Z1970,Z6745,Z1970,Z1970⟩,⟨(R u53 Z2817 53),Z7414,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5161 u56 56) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1256,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1256,Z1256⟩,⟨Z2241,Z6934,Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R Z7738 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R (R Z5307 u56 56) u87 87) u120 120) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u14 Z1508 14),Z6214,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2439,(R Z7118 u94 94),Z2439,Z2439⟩,Z3613⟩,⟨⟨(R u15 Z712 15),(R (R Z5472 u91 91) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1818,(R (R Z6553 u46 46) u94 94),Z1818,Z1818⟩,⟨Z2668,Z7259,Z2668,Z2668⟩,Z3876⟩,⟨⟨(R u4 Z984 4),(R Z5755 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2024 103),Z6781,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2934 121),(R Z7448 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4676,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z5783 u56 56) u106 106) u120 120) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),(R Z6842 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2956 57),(R Z7512 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z5208 u87 87) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1330,Z6010,Z1330,Z1330⟩,⟨(R Z2316 u46 46),Z6983,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z580 68),(R Z5380 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),Z6318,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2492 128),(R Z7168 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3719⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5507 u91 91) u124 124),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1864 68),(R Z6658 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z7304,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4195 u87 87) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z5058 u87 87) u91 91),Z88,Z88⟩,⟨(R Z1123 u94 94),(R (R (R Z5811 u56 56) u120 120) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2162 u46 46),Z6892,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3039 121),Z7586,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z5233 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,Z6082,Z1363,Z1363⟩,⟨Z2347,Z7053,Z2347,Z2347⟩,Z3491⟩,⟨⟨Z644,Z5401,Z644,Z644⟩,⟨(R u65 Z1694 65),Z6394,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7192 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763⟩,⟨⟨Z890,(R Z5569 u124 124),Z890,Z890⟩,⟨(R Z1945 u46 46),(R Z6727 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),Z7364,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4288⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5108,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5843 u56 56) u120 120),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2223,Z6915,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7674 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5282 u87 87) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R Z6153 u46 46),Z1472,Z1472⟩,⟨(R u15 Z2411 15),(R Z7085 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3574⟩,⟨⟨(R u14 Z669 14),(R (R (R Z5427 u56 56) u91 91) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1764 u106 106),(R Z6494 u94 94),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2637,(R Z7238 u94 94),Z2637,Z2637⟩,Z3840⟩,⟨⟨Z941,Z5687,Z941,Z941⟩,⟨Z1974,Z6751,Z1974,Z1974⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7423,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5168 u56 56) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z5895,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6938,Z2248,Z2248⟩,⟨(R u128 Z3243 128),(R (R Z7755 u46 46) u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z5313 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1518,Z6234,Z1518,Z1518⟩,⟨Z2454,Z7125,Z2454,Z2454⟩,Z3639⟩,⟨⟨(R u15 Z716 15),(R Z5481 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1828 4),Z6570,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,(R Z7274 u46 46),Z2681,Z2681⟩,Z3880⟩,⟨⟨(R u4 Z990 4),(R Z5759 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2028 103),Z6787,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2939 121),Z7456,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4606 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4694 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5788 u106 106),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z6846 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,(R Z7525 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z334,(R (R Z5214 u87 87) u91 91),Z334,Z334⟩,⟨Z1338,Z6030,Z1338,Z1338⟩,⟨Z2321,(R Z6998 u94 94),Z2321,Z2321⟩,⟨Z3357,(R Z7844 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5386 u56 56) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6334 u46 46),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2496 128),(R Z7178 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3733⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5547 u56 56) u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1891 53),Z6677,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),Z7323,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4219 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5072 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5819 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z6902,Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R (R Z7593 u46 46) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5254 u56 56) u87 87) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1398,Z6102,Z1398,Z1398⟩,⟨Z2388,Z7066,Z2388,Z2388⟩,Z3531⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5405 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1720,Z6418,Z1720,Z1720⟩,⟨Z2582,Z7196,Z2582,Z2582⟩,Z3780⟩,⟨⟨Z901,(R (R (R Z5581 u56 56) u120 120) u124 124),Z901,Z901⟩,⟨Z1955,Z6734,Z1955,Z1955⟩,⟨(R u53 Z2763 53),(R Z7388 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5114,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1235,(R (R Z5849 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2232,Z6923,Z2232,Z2232⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7693 u46 46) u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R Z5290 u87 87),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1495 u94 94),Z6174,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2420 15),(R Z7097 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3585⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R (R Z5450 u56 56) u91 91) u120 120),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1789,Z6522,Z1789,Z1789⟩,⟨Z2647,(R Z7248 u94 94),Z2647,Z2647⟩,Z3860⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5698 u56 56) u120 120),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u103 Z2010 103),Z6761,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2918 57),(R Z7430 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4574 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5177,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1290,Z5966,Z1290,Z1290⟩,⟨Z2259,(R Z6942 u46 46),Z2259,Z2259⟩,⟨Z3263,Z7770,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z548 4),(R Z5326 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,(R Z6254 u94 94),Z1564,Z1564⟩,⟨Z2472,(R Z7132 u94 94),Z2472,Z2472⟩,Z3649⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5490 u56 56) u91 91) u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1836 4),Z6594,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),(R Z7288 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3884⟩,⟨⟨(R u68 Z1006 68),(R (R Z5765 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2052 u39 39),Z6795,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2944 121),(R Z7475 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4714 u56 56) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,Z5795,Z1093,Z1093⟩,⟨Z2138,(R Z6859 u46 46),Z2138,Z2138⟩,⟨(R u57 Z3003 57),(R Z7535 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1343,Z6046,Z1343,Z1343⟩,⟨Z2328,Z7006,Z2328,Z2328⟩,Z3424⟩,⟨⟨Z595,Z5391,Z595,Z595⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6354,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2500 128),Z7182,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3739⟩,⟨⟨(R u65 Z845 65),Z5552,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R Z6690 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),(R Z7339 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4235 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5086,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z5828 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2213,(R Z6907 u94 94),Z2213,Z2213⟩,⟨(R Z3078 u64 64),Z7630,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5272 u87 87) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1431 96),Z6118,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7072 u94 94),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3547⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1735,Z6442,Z1735,Z1735⟩,⟨Z2602,Z7200,Z2602,Z2602⟩,Z3787⟩,⟨⟨Z913,(R Z5666 u106 106),Z913,Z913⟩,⟨Z1965,Z6739,Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z7400,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5154 u106 106) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1245 57),(R (R Z5859 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2237,Z6927,Z2237,Z2237⟩,⟨(R u128 Z3198 128),Z7720,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5299 u56 56) u87 87) u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1499,(R Z6196 u94 94),Z1499,Z1499⟩,⟨Z2430,Z7107,Z2430,Z2430⟩,Z3593⟩,⟨⟨(R u15 Z708 15),(R (R Z5466 u91 91) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u103 Z1803 103),(R Z6542 u94 94),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2662,(R Z7252 u94 94),Z2662,Z2662⟩,Z3868⟩,⟨⟨(R u4 Z976 4),(R (R Z5704 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2020 103),Z6774,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z2929 57),Z7441,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u14 Z243 14),(R (R Z5188 u56 56) u120 120),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1302,Z5982,Z1302,Z1302⟩,⟨Z2273,Z6962,Z2273,Z2273⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7788,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u4 Z557 4),Z5338,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z6274,Z1568,Z1568⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7141 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R u15 Z724 15),(R (R (R Z5495 u56 56) u91 91) u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1851 68),(R Z6614 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z7296,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5770 u56 56) u106 106) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2057 103),Z6809,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2948 57),Z7481,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4635 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4662 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5776 u106 106) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,Z6830,Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z7501,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z270,(R (R (R Z5204 u56 56) u87 87) u120 120),Z270,Z270⟩,⟨Z1313,Z5998,Z1313,Z1313⟩,⟨(R Z2293 u124 124),Z6976,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3333,Z7810,Z3333,Z3333⟩⟩,⟨⟨(R u4 Z566 4),(R Z5376 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1573 15),Z6302,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2489,Z7164,Z2489,Z2489⟩,Z3713⟩,⟨⟨Z758,(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),Z758,Z758⟩,⟨(R u68 Z1860 68),Z6642,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z7301,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4177 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4720 u56 56) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R (R Z5803 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z2159 u46 46),Z6888,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3015 57),(R Z7578 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5230 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1353,Z6070,Z1353,Z1353⟩,⟨Z2344,Z7042,Z2344,Z2344⟩,Z3467⟩,⟨⟨(R u15 Z612 15),Z5398,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u1 Z1666 1),Z6382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7189,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3759⟩,⟨⟨Z882,(R Z5563 u124 124),Z882,Z882⟩,⟨(R u117 Z1917 117),Z6719,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),(R (R Z7358 u46 46) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5105 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1203 u32 32),(R (R Z5834 u56 56) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z6912,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7648 u46 46) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5277 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,Z6142,Z1469,Z1469⟩,⟨(R u15 Z2405 15),Z7079,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3566⟩,⟨⟨(R u14 Z663 14),(R Z5422 u91 91),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1761,Z6474,Z1761,Z1761⟩,⟨Z2623,Z7229,Z2623,Z2623⟩,Z3833⟩,⟨⟨Z922,(R (R Z5676 u56 56) u120 120),Z922,Z922⟩,⟨Z1971,Z6746,Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z7418,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5162 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6935,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7739 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z5308 u56 56) u87 87) u120 120),Z517,Z517⟩,⟨Z1509,(R Z6218 u46 46),Z1509,Z1509⟩,⟨(R u103 Z2441 103),Z7120,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3620⟩,⟨⟨(R u15 Z713 15),(R Z5474 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1822 4),(R (R Z6554 u46 46) u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,Z7260,Z2674,Z2674⟩,Z3877⟩,⟨⟨(R u4 Z986 4),(R Z5756 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2025 103),Z6782,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2936 121),(R (R Z7449 u46 46) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4678 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5784 u56 56) u106 106) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),(R Z6843 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2977 121),Z7514,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z5210 u87 87) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1335 u94 94),(R Z6014 u46 46),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2318 u46 46),Z6989,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,(R Z7837 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),(R Z5381 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z6322,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2493,Z7173,Z2493,Z2493⟩,Z3722⟩,⟨⟨(R u14 Z771 14),(R Z5508 u91 91),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1871,Z6662,Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z7305,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5059 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1124 u94 94),(R (R Z5812 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,Z6893,Z2189,Z2189⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7588 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5234 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,(R Z6086 u46 46),Z1364,Z1364⟩,⟨Z2376,Z7057,Z2376,Z2376⟩,Z3495⟩,⟨⟨Z645,Z5402,Z645,Z645⟩,⟨(R u65 Z1700 65),Z6402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7193,Z2560,Z2560⟩,Z3775⟩,⟨⟨Z895,Z5570,Z895,Z895⟩,⟨(R Z1949 u46 46),Z6728,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),Z7365,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4291⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5111 u56 56) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1219 96),Z5845,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2224,Z6917,Z2224,Z2224⟩,⟨Z3158,(R Z7678 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z430 65),(R Z5287 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,(R Z6154 u46 46),Z1473,Z1473⟩,⟨Z2413,Z7087,Z2413,Z2413⟩,Z3575⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R (R Z5428 u91 91) u124 124),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1765,Z6502,Z1765,Z1765⟩,⟨Z2639,Z7239,Z2639,Z2639⟩,Z3854⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5689 u56 56) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1975,(R Z6754 u94 94),Z1975,Z1975⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7424 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5171,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),Z5954,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6939,Z2254,Z2254⟩,⟨(R u128 Z3244 128),(R (R Z7759 u46 46) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5317 u91 91) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u14 Z1519 14),Z6238,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2459,(R Z7128 u94 94),Z2459,Z2459⟩,Z3642⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5484 u56 56) u91 91) u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1831 4),Z6581,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2695,(R Z7283 u46 46),Z2695,Z2695⟩,Z3881⟩,⟨⟨(R u68 Z999 68),(R Z5761 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2029 103),Z6788,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2940 121),(R Z7457 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4608 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z5789,Z1087,Z1087⟩,⟨(R u121 Z2125 121),Z6850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),(R Z7526 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5215 u87 87) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1339 u94 94),Z6034,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2322,Z7003,Z2322,Z2322⟩,Z3359⟩,⟨⟨(R u68 Z589 68),(R Z5387 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6338,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2497 128),Z7179,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3735⟩,⟨⟨(R u1 Z819 1),(R (R Z5548 u106 106) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6678,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2741 117),Z7332,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4228 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5074,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5820 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,Z6904,Z2207,Z2207⟩,⟨(R Z3074 u64 64),(R Z7601 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5268 u87 87) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1403,Z6106,Z1403,Z1403⟩,⟨(R (R Z2396 u78 78) u106 106),Z7068,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3534⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5407,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1726,Z6422,Z1726,Z1726⟩,⟨Z2585,Z7197,Z2585,Z2585⟩,Z3782⟩,⟨⟨Z905,(R (R Z5582 u56 56) u120 120),Z905,Z905⟩,⟨Z1959,Z6736,Z1959,Z1959⟩,⟨(R u117 Z2784 117),Z7389,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5134 u56 56) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),Z5852,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6924,Z2233,Z2233⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7694 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5294 u56 56) u87 87) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1496 u94 94),Z6182,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2422 u39 39),Z7098,(R Z2422 u39 39),(R Z2422 u39 39)⟩,Z3586⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z5452 u91 91),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R Z1790 u39 39),Z6526,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2649,(R Z7249 u94 94),Z2649,Z2649⟩,Z3861⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5700,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u103 Z2011 103),Z6764,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2921 57),Z7432,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z4575 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5179 u56 56) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1291,Z5970,Z1291,Z1291⟩,⟨Z2261,Z6943,Z2261,Z2261⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7783 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z551 4),Z5333,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1565 15),Z6262,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7133 u46 46) u94 94),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3674⟩,⟨⟨(R u15 Z721 15),(R (R Z5491 u91 91) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1837 4),Z6602,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7290,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3885⟩,⟨⟨(R u68 Z1008 68),(R Z5766 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6796 u94 94),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u121 Z2945 121),Z7477,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4716 u56 56) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,Z5796,Z1098,Z1098⟩,⟨Z2145,Z6861,Z2145,Z2145⟩,⟨(R u57 Z3010 57),Z7567,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5220 u87 87) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1344,Z6050,Z1344,Z1344⟩,⟨Z2330,Z7028,Z2330,Z2330⟩,Z3452⟩,⟨⟨Z599,(R (R Z5393 u56 56) u120 120),Z599,Z599⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6358,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2502,Z7183,Z2502,Z2502⟩,Z3741⟩,⟨⟨(R u65 Z849 65),(R (R Z5555 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6694 u46 46),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2745 117),(R Z7343 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R (R Z4237 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5087,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1146,(R Z5829 u124 124),Z1146,Z1146⟩,⟨Z2214,Z6908,Z2214,Z2214⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7633 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5273 u56 56) u87 87) u106 106) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1432 96),Z6122,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7073,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3550⟩,⟨⟨(R u14 Z655 14),(R (R Z5413 u56 56) u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1736,(R Z6454 u94 94),Z1736,Z1736⟩,⟨Z2607,(R Z7217 u94 94),Z2607,Z2607⟩,Z3789⟩,⟨⟨Z914,(R Z5667 u106 106),Z914,Z914⟩,⟨Z1966,Z6740,Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z7401 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5157,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z6928 u46 46),Z2238,Z2238⟩,⟨(R Z3209 u94 94),Z7724,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5302 u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1505,Z6202,Z1505,Z1505⟩,⟨(R u103 Z2432 103),(R Z7108 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3594⟩,⟨⟨(R u15 Z709 15),(R (R (R (R Z5469 u56 56) u91 91) u106 106) u120 120),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1805,(R Z6546 u94 94),Z1805,Z1805⟩,⟨Z2663,(R (R Z7253 u46 46) u94 94),Z2663,Z2663⟩,Z3873⟩,⟨⟨(R u4 Z978 4),(R Z5706 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2021 103),(R Z6775 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2930 121),Z7442,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4590⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5189 u56 56) u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1305,Z5986,Z1305,Z1305⟩,⟨Z2275,Z6964,Z2275,Z2275⟩,⟨Z3317,(R Z7791 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z560 4),Z5339,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1569 15),(R Z6278 u46 46),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 Z2483 128),Z7142,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3696⟩,⟨⟨(R u15 Z725 15),(R Z5498 u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1853 68),Z6618,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),(R Z7297 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4142⟩,⟨⟨(R u68 Z1015 68),(R (R Z5771 u106 106) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2058 103),(R Z6819 u94 94),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2949 57),(R Z7483 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23697 ok23697)
