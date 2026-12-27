import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s16400 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 963882477960216652) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169894) (lf 96768163708966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 53332555735073) (lf 3424613)) (node (node (lf 7600770206283894702214) (lf 12617277500) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1116994424494424216) (lf 120960238452816) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 7584194661) (lf 963882479503720524)) (node (node (lf 102815008776331) (lf 6493974567954688507918) (lf 102815008776331) (lf 102815008776331)) (lf 15369609413) (lf 2072821) (lf 7896017207143898185774)) (node (node (lf 1026915284316102818) (lf 1153018271965249562) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 114912858267791) (lf 3416479) (lf 112162668904506))) (node (node (node (lf 303109) (lf 1022407284762116108) (lf 303109) (lf 303109)) (node (lf 11216124826914660876304) (lf 8117450194722365145136) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9003074085041039229124) (lf 3506545)) (node (node (lf 10805715087) (lf 140752723837016) (lf 10805715087) (lf 10805715087)) (lf 1548349) (lf 1135037413527748780) (lf 1144039658738401380)) (node (node (lf 1279055281669750796) (lf 108861181181966) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 4899528773) (lf 66527500640313) (lf 125356003328046)) (node (node (lf 3825541157) (lf 7010510433512864399392) (lf 3825541157) (lf 3825541157)) (lf 114912656949392) (lf 3490079) (lf 1026922976333529146))) (node (node (node (lf 1384593) (lf 1022405086678351898) (lf 1384593) (lf 1384593)) (node (lf 837768498751226002) (lf 17181376568) (lf 837768498751226002) (lf 837768498751226002)) (lf 66528037642343) (lf 3359103)) (node (node (lf 1482899) (lf 1153009474932572172) (lf 1482899) (lf 1482899)) (lf 138551150198956) (lf 16040714415) (lf 138549069316126)) (node (node (lf 105014166282391) (lf 7969714098252183502870) (lf 105014166282391) (lf 105014166282391)) (lf 1663051) (lf 1121530463204868280) (lf 95665028595758)) (node (node (lf 3959791659) (lf 1153022670414479392) (lf 3959791659) (lf 3959791659)) (lf 118761685827734) (lf 3227961) (lf 136353267253326))) (node (node (node (lf 7453250302387237781643) (lf 1044959918857977888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 118760007204926) (lf 34638441930791) (lf 34638441930791)) (lf 909387) (lf 927840488345157684)) (node (node (lf 3825475609) (lf 8117504218126684389388) (lf 3825475609) (lf 3825475609)) (lf 140200551768223) (lf 111830139851395718072385586) (lf 113261241024556)) (node (node (lf 88521290481808) (lf 8117459187627968741398) (lf 88521290481808) (lf 88521290481808)) (lf 100344827939109294114947084) (lf 2089087) (lf 102261024309302)) (node (node (lf 90673421238057828838834188) (lf 114359947362336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14832722075) (lf 3457357) (lf 15301738596)))) (node (node (node (node (lf 548883) (lf 963883576398102606) (lf 548883) (lf 548883)) (node (lf 97318524477583) (lf 8117414160427787976742) (lf 97318524477583) (lf 97318524477583)) (lf 1585320401323032608) (lf 3424615)) (node (node (lf 1187857) (lf 15235268670) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 120960775323736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8389501029) (lf 113258758144078)) (node (node (lf 12550627467) (lf 1153009475066789902) (lf 12550627467) (lf 12550627467)) (lf 98530627489893313900199942) (lf 2007221) (lf 918829986595913774)) (node (node (lf 88858040197222780681601030) (lf 104463939911706) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1071971074416623758) (lf 3260681) (lf 125356808634426))) (node (node (node (lf 319495) (lf 1022435872064864268) (lf 319495) (lf 319495)) (node (lf 97318457409680) (lf 118759067680816) (lf 97318457409680) (lf 97318457409680)) (lf 57731273252903) (lf 3408249)) (node (node (lf 11879456909) (lf 2097379) (lf 11879456909) (lf 11879456909)) (lf 4094124077) (lf 7584210991) (lf 95668115193886)) (node (node (lf 18144022454287) (lf 120955809267726) (lf 18144022454287) (lf 18144022454287)) (lf 5973286981) (lf 13872496543862660726840) (lf 139649654702126)) (node (node (lf 11342766245) (lf 6936768493214165762080) (lf 11342766245) (lf 11342766245)) (lf 1777861) (lf 3457325) (lf 1144016568390123578))) (node (node (node (lf 1646761) (lf 1022438072027676698) (lf 1646761) (lf 1646761)) (node (lf 11363716799950966136882) (lf 8117504244514963456060) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 136904835916005) (lf 3473791)) (node (node (lf 84022336846697872777953286) (lf 6936768482219049484300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638576148511) (lf 13577312605488510795824) (lf 9150620975343705309214)) (node (node (lf 105014032031887) (lf 1153012774138593302) (lf 105014032031887) (lf 105014032031887)) (lf 13893198019) (lf 1007675) (lf 102266661453876)) (node (node (lf 11611234467) (lf 8560136014899087638560) (lf 11611234467) (lf 11611234467)) (lf 53332287348809) (lf 3440955) (lf 126458199326806))) (node (node (node (lf 94567664820362) (lf 1022438072698765348) (lf 94567664820362) (lf 94567664820362)) (node (lf 93696104730989123407855654) (lf 114362363281476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 109412288176133264657432618) (lf 12483354682)) (node (node (lf 10805780631) (lf 8560280119092047478796) (lf 10805780631) (lf 10805780631)) (lf 1144019321196232862) (lf 16376414386) (lf 11543642156)) (node (node (lf 10805772432) (lf 8560226081394077073430) (lf 10805772432) (lf 10805772432)) (lf 121510062301325) (lf 1720444884832075838) (lf 786486)) (node (node (lf 6936768500368374268044) (lf 8560280130087163756576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14765605018) (lf 3490127) (lf 15435956326)))) (node (node (node (node (lf 1204363) (lf 1026933971449806926) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 17181229094) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1876195) (lf 3391851)) (node (node (lf 5435957263) (lf 1044959921273897028) (lf 5435957263) (lf 5435957263)) (node (lf 105016045559963) (lf 17181769832) (lf 105016045559963) (lf 105016045559963)) (lf 8389500973) (lf 1144027564110495822)) (node (node (lf 6241394715) (lf 1153012773601722382) (lf 6241394715) (lf 6241394715)) (lf 127008023044291) (lf 8121147447) (lf 7896044228741662457902)) (node (node (lf 1035923583082487942) (lf 1153035864151556122) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 62127843434573) (lf 3244303) (lf 138550948364346))) (node (node (node (lf 1368199) (lf 1022405085873045518) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 104465953177656) (lf 3691421747) (lf 3691421747)) (lf 128108608413863) (lf 3187075)) (node (node (lf 14027202705) (lf 7674521151578461880332) (lf 14027202705) (lf 14027202705)) (lf 8389107765) (lf 8523735119) (lf 112160789856286)) (node (node (lf 34636831121423) (lf 7674539171474529533974) (lf 34636831121423) (lf 34636831121423)) (lf 13490512069) (lf 136905641238713) (lf 918829989012013102)) (node (node (lf 11879653541) (lf 8560081971703559094304) (lf 11879653541) (lf 11879653541)) (lf 1761367) (lf 3522863) (lf 126457528238156))) (node (node (node (lf 9597722763) (lf 1022408385615937568) (lf 9597722763) (lf 9597722763)) (node (lf 12416622771) (lf 120958896275516) (lf 12416622771) (lf 12416622771)) (lf 1049465172316979368) (lf 927828393717252126)) (node (node (lf 711652314142883974) (lf 1153018271025725452) (lf 711652314142883974) (lf 711652314142883974)) (lf 69823216705567) (lf 958563) (lf 8412499018511429255212)) (node (node (lf 855771900802154638) (lf 101165136543766) (lf 855771900802154638) (lf 855771900802154638)) (lf 1663115) (lf 14020088513050675216444) (lf 117659824472116)) (node (node (lf 12550758539) (lf 1153025968949411872) (lf 12550758539) (lf 12550758539)) (lf 12691900403601495359512) (lf 3277119) (lf 139652339056726))) (node (node (node (lf 1171471) (lf 1022431476434206768) (lf 1171471) (lf 1171471)) (node (lf 11511308765289750265880) (lf 17181474884) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1941675) (lf 13825064965)) (node (node (lf 1515673) (lf 5903633721598635327502) (lf 1515673) (lf 1515673)) (lf 13624729795) (lf 8121131061) (lf 918828889500385324)) (node (node (lf 12013887651) (lf 1153042460952985622) (lf 12013887651) (lf 12013887651)) (lf 8707854107422429315212) (lf 17114710206) (lf 17046683702)) (node (node (lf 8707709974640019669132) (lf 1153049058693939232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321741) (lf 3277145) (lf 16643981424)))) (node (node (node (node (lf 1597587) (lf 125351842578528) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 1153024870511509552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1876069) (lf 3408241)) (node (node (lf 3288604689) (lf 15235416144) (lf 3288604689) (lf 3288604689)) (lf 855787295844221082) (lf 15906676909) (lf 117656804786262)) (node (node (lf 4093911053) (lf 7674692289463813898254) (lf 4093911053) (lf 4093911053)) (lf 8486466154191170060422) (lf 7986798679) (lf 112161863598126)) (node (node (lf 3288670247) (lf 1153049058291286042) (lf 3288670247) (lf 3288670247)) (lf 114912791199944) (lf 3162391) (lf 7896134307331279798330))) (node (node (node (lf 1253511) (lf 15234875406) (lf 1253511) (lf 1253511)) (node (lf 12148170915) (lf 1153035866164822072) (lf 12148170915) (lf 12148170915)) (lf 1071983720075411622) (lf 3441021)) (node (node (lf 1466515) (lf 7674566187574735667212) (lf 1466515) (lf 1466515)) (lf 139100906021037) (lf 16040911055) (lf 125354929586206)) (node (node (lf 10551816850933027127318) (lf 6936696430122569564182) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 14027399365) (lf 136904835801273) (lf 927837188266770478)) (node (node (lf 15637815465) (lf 7674674284960909033504) (lf 15637815465) (lf 15637815465)) (lf 12618104419557713788950) (lf 3473717) (lf 117661569302606))) (node (node (node (lf 10403045515) (lf 1022431475360464928) (lf 10403045515) (lf 10403045515)) (node (lf 12685090997) (lf 17181409340) (lf 12685090997) (lf 12685090997)) (lf 909421) (lf 11678048302)) (node (node (lf 963857191810515078) (lf 1153024868095590412) (lf 963857191810515078) (lf 963857191810515078)) (lf 11732696719070564040734) (lf 974899) (lf 102266124582956)) (node (node (lf 6509830175) (lf 104463671476246) (lf 6509830175) (lf 6509830175)) (lf 51132727140365) (lf 1153060609204256988) (lf 136351522422836)) (node (node (lf 26941055082509) (lf 7674737335355692335136) (lf 26941055082509) (lf 26941055082509)) (lf 136903762043033) (lf 3260743) (lf 16643981408))) (node (node (node (lf 96217938927759) (lf 1022424879901212728) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716906541208) (lf 120959567364166) (lf 101716906541208) (lf 101716906541208)) (lf 1859787) (lf 1106016)) (node (node (lf 1269787) (lf 6493947546356924235790) (lf 1269787) (lf 1269787)) (lf 11953940561512800755716) (lf 16980582645) (lf 6862999539014284247086)) (node (node (lf 99517413499043) (lf 6936696432321592819738) (lf 99517413499043) (lf 99517413499043)) (lf 12322920481182758551622) (lf 141304291885304) (lf 1035945568885194806)) (node (node (lf 34637904994343) (lf 1153024869706203172) (lf 34637904994343) (lf 34637904994343)) (lf 2072797) (lf 3473761) (lf 139654620758136))))) (node (node (node (node (node (lf 286731) (lf 1026932871938179148) (lf 286731) (lf 286731)) (node (lf 91277957943849737030778894) (lf 1153018272770555942) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 53332287299617) (lf 3457381)) (node (node (lf 7600842263877932630150) (lf 15235252284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 1153042464845299792) (lf 1531963) (lf 1531963)) (lf 8389533805) (lf 112159246516300)) (node (node (lf 10671579275) (lf 7674566188674247294990) (lf 10671579275) (lf 10671579275)) (lf 1026932878649893058) (lf 16980549813) (lf 8412526041208705155118)) (node (node (lf 1026919682362613922) (lf 101165404979226) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1071971074416656582) (lf 3514795) (lf 113262180548666))) (node (node (node (lf 565253) (lf 1022413881831981068) (lf 565253) (lf 565253)) (node (lf 97318524526761) (lf 8117504237917893689392) (lf 97318524526761) (lf 97318524526761)) (lf 9003074085041039229092) (lf 3359091)) (node (node (lf 11879456911) (lf 15235514460) (lf 11879456911) (lf 11879456911)) (lf 33539064504365) (lf 7584211047) (lf 126452897808486)) (node (node (lf 1279072875734843404) (lf 8117504219226196017166) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 5436416071) (lf 13872496543863466164312) (lf 11677859886)) (node (node (lf 7046766629) (lf 7674593220167616217120) (lf 7046766629) (lf 7046766629)) (lf 14832836805) (lf 3227943) (lf 102262098362426))) (node (node (node (lf 1646737) (lf 1022413882771505178) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 104466221613116) (lf 1482805) (lf 1482805)) (lf 62129454243913) (lf 3383707)) (node (node (lf 12080840850) (lf 7231862344203410636812) (lf 12080840850) (lf 12080840850)) (lf 138551150149804) (lf 62129454063665) (lf 139648580960286)) (node (node (lf 105014166282383) (lf 87970996813846) (lf 105014166282383) (lf 105014166282383)) (lf 5302231115) (lf 1153058409375531192) (lf 1144009971320225838)) (node (node (lf 3959808043) (lf 7010609512704666730528) (lf 3959808043) (lf 3959808043)) (lf 118761685827734) (lf 3277113) (lf 138552290541646))) (node (node (node (lf 1155085) (lf 1022408385884373028) (lf 1155085) (lf 1155085)) (node (lf 34638441930775) (lf 120959030493246) (lf 34638441930775) (lf 34638441930775)) (lf 909355) (lf 113258757996598)) (node (node (lf 5972959257) (lf 114358605185036) (lf 5972959257) (lf 5972959257)) (lf 105015844126878) (lf 2007267) (lf 11543511084)) (node (node (lf 10805821592) (lf 108861718052886) (lf 10805821592) (lf 10805821592)) (lf 100344827939109294114897932) (lf 1720444884832141422) (lf 13690830902)) (node (node (lf 97318390243469) (lf 1153035864554209312) (lf 97318390243469) (lf 97318390243469)) (lf 1802442) (lf 3408207) (lf 136354743648356)))) (node (node (node (node (lf 1138823) (lf 963883577471844430) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 104464745218086) (lf 105015240155279) (lf 105015240155279)) (lf 1585320401054597152) (lf 3457383)) (node (node (lf 1140973581) (lf 1022431477776384068) (lf 1140973581) (lf 1140973581)) (node (lf 94905178115550791936065562) (lf 17181638744) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7315693645) (lf 1026933973798649934)) (node (node (lf 837756402512576650) (lf 7674593210272011567118) (lf 837756402512576650) (lf 837756402512576650)) (lf 98531217785703672605851654) (lf 8523817079) (lf 95663954509870)) (node (node (lf 783718705347707014) (lf 7674728324857902694426) (lf 783718705347707014) (lf 783718705347707014)) (lf 1071970524325265550) (lf 3293449) (lf 126456320278586))) (node (node (node (lf 581639) (lf 1022438071088152588) (lf 581639) (lf 581639)) (node (lf 97318457376912) (lf 17181311024) (lf 97318457376912) (lf 97318457376912)) (lf 108203214782563847118798918) (lf 3424633)) (node (node (lf 14026940557) (lf 140753059471464) (lf 14026940557) (lf 14026940557)) (lf 68723570860077) (lf 8523735143) (lf 98966650126366)) (node (node (lf 34636831121435) (lf 1153042460416114702) (lf 34636831121435) (lf 34636831121435)) (lf 7047028805) (lf 141303956283625) (lf 7600977388355065577518)) (node (node (lf 11879653543) (lf 7674638256163890004000) (lf 11879653543) (lf 11879653543)) (lf 2007257) (lf 3359023) (lf 113263388508236))) (node (node (node (lf 900812294652559494) (lf 15234973722) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 11363716799950764785700) (lf 114361826410556) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 136904835899593) (lf 3506559)) (node (node (lf 84023517438318590189256710) (lf 7231916387398939181068) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705591) (lf 13577312605488242360368) (lf 6862972516317008347180)) (node (node (lf 720663361889681550) (lf 96767089967126) (lf 720663361889681550) (lf 720663361889681550)) (lf 1695947) (lf 2072701) (lf 837768493180338228)) (node (node (lf 12550774955) (lf 1153024869437767712) (lf 12550774955) (lf 12550774955)) (lf 66526963769431) (lf 3473723) (lf 14362214486))) (node (node (node (lf 112159850864778) (lf 15235055652) (lf 112159850864778) (lf 112159850864778)) (node (lf 93696104730988573316399126) (lf 1153035866970128452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1958125) (lf 927843786880041018)) (node (node (lf 12416393367) (lf 1153042460281896972) (lf 12416393367) (lf 12416393367)) (lf 139650795946142) (lf 2007157) (lf 136350985551916)) (node (node (lf 11208532131) (lf 1153035863883120662) (lf 11208532131) (lf 11208532131)) (lf 8707854109071898132676) (lf 17181958382) (lf 15301640246)) (node (node (lf 8707709976289488486564) (lf 1153042461624074272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1654938) (lf 3424599) (lf 136354877866086)))) (node (node (node (node (lf 1335435) (lf 1144027563506401358) (lf 1335435) (lf 1335435)) (node (lf 8781442908838841073806) (lf 7674692308155511570480) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1892579) (lf 3457387)) (node (node (lf 2214731789) (lf 15235334214) (lf 2214731789) (lf 2214731789)) (lf 103916399648923) (lf 7315497005) (lf 117656804655190)) (node (node (lf 4093861901) (lf 7674638246268285353998) (lf 4093861901) (lf 4093861901)) (lf 127008023109831) (lf 8523800679) (lf 837765194645454894)) (node (node (lf 1035923583015338118) (lf 8560280126788628873242) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 62128917192783) (lf 3260687) (lf 139650460008506))) (node (node (node (lf 1630343) (lf 1022408384407977998) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 1153025970560024632) (lf 3959857203) (lf 3959857203)) (lf 1071984270166999238) (lf 3375485)) (node (node (lf 1812127763) (lf 7674539165976971395084) (lf 1812127763) (lf 1812127763)) (lf 8389107757) (lf 8523735087) (lf 113260301500446)) (node (node (lf 17044242358287) (lf 84672461881366) (lf 17044242358287) (lf 17044242358287)) (lf 14027399367) (lf 141303956185305) (lf 927837187193028654)) (node (node (lf 12416524453) (lf 1153018272367902752) (lf 12416524453) (lf 12416524453)) (lf 48934106587207) (lf 3244337) (lf 13691125836))) (node (node (node (lf 10403029131) (lf 1022413883174158368) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995749) (lf 8560280145480326545468) (lf 103915996995749) (lf 103915996995749)) (lf 9150634525732254580904) (lf 1144001175831429150)) (node (node (lf 7895918115861830975622) (lf 1153022669072302092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307647519) (lf 958547) (lf 98967589650476)) (node (node (lf 855771350710796430) (lf 1153022669743390742) (lf 855771350710796430) (lf 855771350710796430)) (lf 1679437) (lf 14020088513050138345532) (lf 12080382004)) (node (node (lf 6862972516324592599178) (lf 7305793446681575456800) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 103972048137830297584074776) (lf 3350935) (lf 15301640288))) (node (node (node (lf 43433863667727) (lf 1022438073504071728) (lf 43433863667727) (lf 43433863667727)) (node (lf 11511308765289616048152) (lf 8117504250012521594950) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1958115) (lf 13825064967)) (node (node (lf 1777817) (lf 6124994650483552600078) (lf 1777817) (lf 1777817)) (lf 1017924579749298371) (lf 8389566565) (lf 9298077842039919706156)) (node (node (lf 8338730055520019054755) (lf 127553416003606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8707854109071898083468) (lf 141304359002361) (lf 963883575726948406)) (node (node (lf 8707709976289488437388) (lf 6789149506826970382372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8389402717) (lf 3318163) (lf 16912449648)))) (node (node (node (node (lf 1597603) (lf 126451354222688) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 104465416306736) (lf 1450033) (lf 1450033)) (lf 57731139018789) (lf 3441009)) (node (node (lf 5436088337) (lf 1044959922079203408) (lf 5436088337) (lf 5436088337)) (lf 855787295844155546) (lf 16980484301) (lf 1117010364392734806)) (node (node (lf 6241394701) (lf 103363622961166) (lf 6241394701) (lf 6241394701)) (lf 8486466157489772093574) (lf 7986798647) (lf 113261375242286)) (node (node (lf 3825541159) (lf 7231862355198526914592) (lf 3825541159) (lf 3825541159)) (lf 941365585509941392) (lf 3227927) (lf 927843785336537146))) (node (node (node (lf 1384583) (lf 1022405086409916438) (lf 1384583) (lf 1384583)) (node (lf 12148170899) (lf 118759604551736) (lf 12148170899) (lf 12148170899)) (lf 1908841) (lf 3473789)) (node (node (lf 10403111059) (lf 8117288045344570212364) (lf 10403111059) (lf 10403111059)) (lf 139100905971885) (lf 16040911023) (lf 126454441230366)) (node (node (lf 88521357615255) (lf 7010483406417541988374) (lf 88521357615255) (lf 88521357615255)) (lf 14564335817) (lf 1153058410180968664) (lf 963865984212058158)) (node (node (lf 15637881001) (lf 7969822190140798730272) (lf 15637881001) (lf 15637881001)) (lf 12618104419007622332438) (lf 3424567) (lf 13825212494))) (node (node (node (lf 11476787339) (lf 1022435873407041568) (lf 11476787339) (lf 11476787339)) (node (lf 12416622757) (lf 108864402407486) (lf 12416622757) (lf 12416622757)) (lf 893027) (lf 95666572099630)) (node (node (lf 2214797335) (lf 104463000387596) (lf 2214797335) (lf 2214797335)) (lf 105015911243935) (lf 811091) (lf 7527109346167288709164)) (node (node (lf 6509830169) (lf 1153025968278323222) (lf 6509830169) (lf 6509830169)) (lf 51132458639373) (lf 1153060609204256956) (lf 138550545711156)) (node (node (lf 33538393350157) (lf 8117459193125526880288) (lf 33538393350157) (lf 33538393350157)) (lf 16711885001) (lf 3342663) (lf 16912449632))) (node (node (node (lf 113810124972175) (lf 140752723574840) (lf 113810124972175) (lf 113810124972175)) (node (lf 136351858458792) (lf 17181491270) (lf 136351858458792) (lf 136351858458792)) (lf 1859755) (lf 1106032)) (node (node (lf 3959676955) (lf 84671925010446) (lf 3959676955) (lf 3959676955)) (lf 125907840311491) (lf 16712114405) (lf 98967723868206)) (node (node (lf 99517413531813) (lf 87971265249306) (lf 99517413531813) (lf 99517413531813)) (lf 12322920481182758551566) (lf 17249059068) (lf 126450683084854)) (node (node (lf 26941189316623) (lf 7674728330355460833316) (lf 26941189316623) (lf 26941189316623)) (lf 16980353229) (lf 3490145) (lf 139654889193596))))) (node (node (node (node (node (lf 548875) (lf 112157703012428) (lf 548875) (lf 548875)) (node (lf 97318524510351) (lf 1153022670817132582) (lf 97318524510351) (lf 97318524510351)) (lf 1585320401323098192) (lf 3359079)) (node (node (lf 7600842271574581174406) (lf 1044959920737026108) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 94905178124558541550665770) (lf 127557308317776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7584194637) (lf 1144026464598868044)) (node (node (lf 12550660251) (lf 8117288046444081840142) (lf 12550660251) (lf 12550660251)) (lf 1630279) (lf 2007269) (lf 837765192095285294)) (node (node (lf 1368103) (lf 1153022670011826202) (lf 1368103) (lf 1368103)) (lf 936862535504150670) (lf 3547567) (lf 117660227125306))) (node (node (node (lf 122887) (lf 1022418279878557708) (lf 122887) (lf 122887)) (node (lf 97318524526737) (lf 114361021104176) (lf 97318524526737) (lf 97318524526737)) (lf 9003056068993060733092) (lf 3424627)) (node (node (lf 14026940559) (lf 1044959922884509788) (lf 14026940559) (lf 14026940559)) (lf 4094124085) (lf 8523751535) (lf 1144052852877934716)) (node (node (lf 1302559) (lf 114358739402766) (lf 1302559) (lf 1302559)) (lf 5973286983) (lf 13872496543863466164280) (lf 136351119769646)) (node (node (lf 3825606697) (lf 1153012774809681952) (lf 3825606697) (lf 3825606697)) (lf 16443482329) (lf 3260711) (lf 1135009369001033786))) (node (node (node (lf 1384601) (lf 1022431474957811738) (lf 1384601) (lf 1384601)) (node (lf 33538930286629) (lf 8117459208518689669180) (lf 33538930286629) (lf 33538930286629)) (lf 66528037642341) (lf 3408255)) (node (node (lf 1237015) (lf 1153011673955860492) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 13577312605488510992464) (lf 8486529181489698734110)) (node (node (lf 87421577519247) (lf 8560009908611962896406) (lf 87421577519247) (lf 87421577519247)) (lf 13893214411) (lf 1024123) (lf 12080037940)) (node (node (lf 3959775243) (lf 7674692299359418548256) (lf 3959775243) (lf 3959775243)) (lf 14430027926) (lf 3359035) (lf 139651802185806))) (node (node (node (lf 5167751181) (lf 1022418281489170468) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 17181425726) (lf 31339772698647) (lf 31339772698647)) (lf 811051) (lf 9060483126)) (node (node (lf 5973155865) (lf 1153035863212032012) (lf 5973155865) (lf 5973155865)) (lf 139650796044462) (lf 2007219) (lf 125355869110316)) (node (node (lf 10805821584) (lf 8117504223624242528278) (lf 10805821584) (lf 10805821584)) (lf 121510062301381) (lf 14093884496544902529086) (lf 13825065014)) (node (node (lf 103915728511117) (lf 118757993938976) (lf 103915728511117) (lf 103915728511117)) (lf 1802394) (lf 3440975) (lf 138553766936676)))) (node (node (node (node (lf 1204359) (lf 9298122896727891165262) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 1153025969352065062) (lf 131403519221903) (lf 131403519221903)) (lf 827491) (lf 3539303)) (node (node (lf 2214731791) (lf 1022438074846249028) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124557991190806554) (lf 127558113624156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7315693613) (lf 113258758275150)) (node (node (lf 2214813709) (lf 7969741115451901263886) (lf 2214813709) (lf 2214813709)) (lf 118211393151171) (lf 8121147495) (lf 102266258800686)) (node (node (lf 8486285992611741450374) (lf 7969930273233320935450) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1712209) (lf 3326217) (lf 12483166266))) (node (node (node (lf 1171591) (lf 15234859020) (lf 1171591) (lf 1171591)) (node (lf 97318323159184) (lf 7674692312553558081592) (lf 97318323159184) (lf 97318323159184)) (lf 108203214782563847118798886) (lf 3449251)) (node (node (lf 11879587985) (lf 5903597691702104670220) (lf 11879587985) (lf 11879587985)) (lf 8389107771) (lf 7449927759) (lf 10603642910)) (node (node (lf 18144022421519) (lf 17181032462) (lf 18144022421519) (lf 18144022421519)) (lf 5973352521) (lf 141303956283609) (lf 918829987938271278)) (node (node (lf 12416524455) (lf 8117360113933724549152) (lf 12416524455) (lf 12416524455)) (lf 1810629) (lf 3440943) (lf 117661435084876))) (node (node (node (lf 1006739467) (lf 1044959918455324698) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447603) (lf 1153035866433257532) (lf 103916265447603) (lf 103916265447603)) (lf 1117020816129425608) (lf 3539327)) (node (node (lf 84023517546408279848181766) (lf 7674638245168773726220) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 34638576082975) (lf 13577312604388730732592) (lf 95669054717996)) (node (node (lf 855771900802187414) (lf 7674674279463350894614) (lf 855771900802187414) (lf 855771900802187414)) (lf 13893197963) (lf 14020088513050675347548) (lf 112162266251316)) (node (node (lf 11611234443) (lf 104464342564896) (lf 11611234443) (lf 11611234443)) (lf 53332287348761) (lf 3506491) (lf 136353804124246))) (node (node (node (lf 112161729912970) (lf 1044959919126413348) (lf 112161729912970) (lf 112161729912970)) (node (lf 1515577) (lf 120959433146436) (lf 1515577) (lf 1515577)) (lf 1941731) (lf 102263641866298)) (node (node (lf 14563877015) (lf 17181016076) (lf 14563877015) (lf 14563877015)) (lf 4765294659) (lf 8389599349) (lf 138550008840236)) (node (node (lf 12013838499) (lf 1153040261929697302) (lf 12013838499) (lf 12013838499)) (lf 8117504253868195217548) (lf 17181958334) (lf 917558)) (node (node (lf 8707655931444491223180) (lf 127554087092256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1810525) (lf 3473751) (lf 138553901154406)))) (node (node (node (node (lf 1597579) (lf 1144031961552912470) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 8117414165925346115632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1859779) (lf 3285391)) (node (node (lf 3288473613) (lf 1022438075651555408) (lf 3288473613) (lf 3288473613)) (lf 105015911276699) (lf 16980484325) (lf 1026938371845161046)) (node (node (lf 6241345549) (lf 96766553096206) (lf 6241345549) (lf 6241345549)) (lf 7896134315035445444742) (lf 8523800663) (lf 8412553062806469427246)) (node (node (lf 1384489) (lf 1153042461221421082) (lf 1384489) (lf 1384489)) (lf 62128917192781) (lf 3293455) (lf 918836585008037946))) (node (node (node (lf 79791760605869320014184452) (lf 1022413881966198798) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959873587) (lf 114361557975096) (lf 3959873587) (lf 3959873587)) (lf 1071984270166999206) (lf 3391869)) (node (node (lf 1237139) (lf 1153006176397639692) (lf 1237139) (lf 1237139)) (lf 103916399665325) (lf 7449731119) (lf 117658348077086)) (node (node (lf 34636696870935) (lf 6125039690877872898070) (lf 34636696870935) (lf 34636696870935)) (lf 14564270279) (lf 141303956185273) (lf 8412643134799017001006)) (node (node (lf 15637749925) (lf 6936804522011184791584) (lf 15637749925) (lf 15637749925)) (lf 65426915254343) (lf 3309873) (lf 138552156323916))) (node (node (node (lf 11476770955) (lf 1022420480244023328) (lf 11476770955) (lf 11476770955)) (node (lf 12685058227) (lf 1153042463503122492) (lf 12685058227) (lf 12685058227)) (lf 1117020816129196200) (lf 11543830572)) (node (node (lf 963853893275631750) (lf 7674692288364302270476) (lf 963853893275631750) (lf 963853893275631750)) (lf 69823216672815) (lf 958515) (lf 810742497369554988)) (node (node (lf 2214846489) (lf 7674692293861860409366) (lf 2214846489) (lf 2214846489)) (lf 51132727140421) (lf 114852565098911132447113276) (lf 126455917625396)) (node (node (lf 1417261) (lf 7674728328156437577760) (lf 1417261) (lf 1417261)) (lf 12691900407449987383320) (lf 3547567) (lf 15435874400))) (node (node (node (lf 81604190059559036492267526) (lf 140752723509296) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 136901614280873) (lf 114362497499206) (lf 136901614280873) (lf 136901614280873)) (lf 1958091) (lf 13825531982)) (node (node (lf 12416458905) (lf 8117243010447808053262) (lf 12416458905) (lf 12416458905)) (lf 1613893) (lf 8389566517) (lf 927836087681400876)) (node (node (lf 1351717) (lf 17181098006) (lf 1351717) (lf 1351717)) (lf 1695823) (lf 141304291885304) (lf 113256140750902)) (node (node (lf 1433647) (lf 7674638258362913259556) (lf 1433647) (lf 1433647)) (lf 8389369933) (lf 3375457) (lf 17046683760)))) (node (node (node (node (lf 873787397950750854) (lf 1022401787203895308) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 62125695688749) (lf 1153025970023153712) (lf 62125695688749) (lf 62125695688749)) (lf 107598678076773038304280644) (lf 3457393)) (node (node (lf 5436219409) (lf 140752723771472) (lf 5436219409) (lf 5436219409)) (lf 846779546229620890) (lf 16980484269) (lf 126452897726560)) (node (node (lf 6241624097) (lf 104463134605326) (lf 6241624097) (lf 6241624097)) (lf 8486466157489704943750) (lf 7986667575) (lf 117659421818926)) (node (node (lf 7046766631) (lf 6789149504627947126816) (lf 7046766631) (lf 7046766631)) (lf 114912791199888) (lf 3277079) (lf 963872581281824826))) (node (node (node (lf 1646727) (lf 1022425977131155478) (lf 1646727) (lf 1646727)) (node (lf 12550824099) (lf 1153040264211398712) (lf 12550824099) (lf 12550824099)) (lf 62129454243941) (lf 3506557)) (node (node (lf 12013723795) (lf 87970325725196) (lf 12013723795) (lf 12013723795)) (lf 103916332548268) (lf 17114718415) (lf 10604118046)) (node (node (lf 88521357615247) (lf 7305631311597431685142) (lf 88521357615247) (lf 88521357615247)) (lf 15638077641) (lf 1153058410180968632) (lf 963865985285799982)) (node (node (lf 1400875) (lf 101165807632416) (lf 1400875) (lf 1400875)) (lf 14497276102) (lf 3473719) (lf 126457662455886))) (node (node (node (lf 13624270987) (lf 1022438072430329888) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 114361960628286) (lf 12685058213) (lf 12685058213)) (lf 893003) (lf 95666572230702)) (node (node (lf 3825410071) (lf 107761535320076) (lf 3825410071) (lf 3825410071)) (lf 140200551866543) (lf 811059) (lf 837764095133827116)) (node (node (lf 6509830161) (lf 7674728322658879438870) (lf 6509830161) (lf 6509830161)) (lf 100344827939109294114947140) (lf 1153060609204125884) (lf 139650057355316)) (node (node (lf 33538124849165) (lf 108862389141536) (lf 33538124849165) (lf 33538124849165)) (lf 16711884953) (lf 3375437) (lf 17046683744))) (node (node (node (lf 113811198828687) (lf 1022431477239513148) (lf 113811198828687) (lf 113811198828687)) (node (lf 136351858458776) (lf 8117540284307098763344) (lf 136351858458776) (lf 136351858458776)) (lf 1663147) (lf 16912539772)) (node (node (lf 102815008776339) (lf 8559982882616152113166) (lf 102815008776339) (lf 102815008776339)) (lf 15369543875) (lf 2040053) (lf 7527082325669036064814)) (node (node (lf 125906229502117) (lf 1153009475872096282) (lf 125906229502117) (lf 125906229502117)) (lf 12322920481182758518798) (lf 17249059064) (lf 7516979254)) (node (node (lf 34637904994319) (lf 7969876235535350530084) (lf 34637904994319) (lf 34637904994319)) (lf 53332555800657) (lf 3514795) (lf 7896134317226884448332))))) (node (node (node (node (node (lf 286739) (lf 1144026463994773580) (lf 286739) (lf 286739)) (node (lf 105015240155303) (lf 7674692302657953431590) (lf 105015240155303) (lf 105015240155303)) (lf 1585320401323098144) (lf 3408231)) (node (node (lf 7600842271574514024582) (lf 12751495230) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 94905178124558541550665754) (lf 17181573200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584194605) (lf 963883579015348302)) (node (node (lf 12550627475) (lf 87970459942926) (lf 12550627475) (lf 12550627475)) (lf 56630687948871) (lf 16443547829) (lf 11677384750)) (node (node (lf 56628540203047) (lf 103364428267546) (lf 56628540203047) (lf 56628540203047)) (lf 1071971074416656526) (lf 3383707) (lf 12483035194))) (node (node (node (lf 188423) (lf 1022431474018287628) (lf 188423) (lf 188423)) (node (lf 97318457409704) (lf 1153035865627951152) (lf 97318457409704) (lf 97318457409704)) (lf 9003074083391570215076) (lf 3252619)) (node (node (lf 10805715085) (lf 15571116136) (lf 10805715085) (lf 10805715085)) (lf 68723570860085) (lf 7584211023) (lf 94568603549726)) (node (node (lf 18144022454295) (lf 118756785979406) (lf 18144022454295) (lf 18144022454295)) (lf 5436416069) (lf 13872496543863466033208) (lf 138550143057966)) (node (node (lf 7046832169) (lf 6789194540624220913696) (lf 7046832169) (lf 7046832169)) (lf 1810649) (lf 3375405) (lf 1144016568389992506))) (node (node (node (lf 1646745) (lf 1022435873004388378) (lf 1646745) (lf 1646745)) (node (lf 93091568025198314593337380) (lf 108864268189756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 62129454227497) (lf 3441023)) (node (node (lf 47832447049751) (lf 8560036924712169029644) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148527) (lf 13577312605488510992432) (lf 9150611968144450551838)) (node (node (lf 105014032031895) (lf 1153009475603660822) (lf 105014032031895) (lf 105014032031895)) (lf 1679563) (lf 1040507) (lf 98962489393204)) (node (node (lf 11745468587) (lf 103364830920736) (lf 11745468587) (lf 11745468587)) (lf 1777753) (lf 3391803) (lf 14362083414))) (node (node (node (lf 81000834017446539126980612) (lf 1022431475628900388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1153049060707205182) (lf 34638307581975) (lf 34638307581975)) (lf 614443) (lf 126452897726518)) (node (node (lf 1253527) (lf 120955675049996) (lf 1253527) (lf 1253527)) (lf 139650796044446) (lf 1859763) (lf 126455380754476)) (node (node (lf 88521290481808) (lf 114359276273686) (lf 88521290481808) (lf 88521290481808)) (lf 130306960662733) (lf 1720444884832141374) (lf 14362001462)) (node (node (lf 103915460010125) (lf 120957017227296) (lf 103915460010125) (lf 103915460010125)) (lf 14765605018) (lf 3457359) (lf 139653278580836)))) (node (node (node (node (lf 1597575) (lf 9371909873022863589454) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 114360350015526) (lf 105015105872015) (lf 105015105872015)) (lf 843875) (lf 3359083)) (node (node (lf 3288473615) (lf 15235317828) (lf 3288473615) (lf 3288473615)) (node (lf 105016045559987) (lf 17181671516) (lf 105016045559987) (lf 105016045559987)) (lf 8389501005) (lf 1135020364855738446)) (node (node (lf 4093911067) (lf 91268994875406) (lf 4093911067) (lf 4093911067)) (lf 127007486173379) (lf 8121147479) (lf 7527109347266800336942)) (node (node (lf 1035920284480454790) (lf 114359544709146) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 53331750412365) (lf 3326221) (lf 136351925076026))) (node (node (node (lf 1237127) (lf 1044959917515800588) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 1153024871048380472) (lf 1466419) (lf 1466419)) (lf 108203214782563297027211302) (lf 3473785)) (node (node (lf 14027071633) (lf 7674485122781442850828) (lf 14027071633) (lf 14027071633)) (lf 4094074925) (lf 7449927727) (lf 102265185058846)) (node (node (lf 34636831121431) (lf 6493947550754970746902) (lf 34636831121431) (lf 34636831121431)) (lf 7047094345) (lf 136905641238745) (lf 8412634127599762243630)) (node (node (lf 15637749927) (lf 96767761055776) (lf 15637749927) (lf 15637749927)) (lf 134155184308420) (lf 3457327) (lf 13690994764))) (node (node (node (lf 1812062219) (lf 1022407286104293408) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740197) (lf 118759872987196) (lf 101716973740197) (lf 101716973740197)) (lf 1117020816129425576) (lf 918821194462494750)) (node (node (lf 118208171548823) (lf 8117360102938608271372) (lf 118208171548823) (lf 118208171548823)) (lf 69823216705583) (lf 974965) (lf 7527055302971760164908)) (node (node (lf 855771900802187406) (lf 7969822184643240591382) (lf 855771900802187406) (lf 855771900802187406)) (lf 1663171) (lf 14020088513050675347516) (lf 113261777895476)) (node (node (lf 12550791339) (lf 8560145022098342395936) (lf 12550791339) (lf 12550791339)) (lf 12691792317210438467608) (lf 3522875) (lf 138552827412566))) (node (node (node (lf 112161729937549) (lf 1044959919260631078) (lf 112161729937549) (lf 112161729937549)) (node (lf 66524279136309) (lf 1153042464039993412) (lf 66524279136309) (lf 66524279136309)) (lf 1941707) (lf 13691314252)) (node (node (lf 1319065) (lf 1153049057351761932) (lf 1319065) (lf 1319065)) (lf 13356277955) (lf 8121131109) (lf 139649520484396)) (node (node (lf 12013854883) (lf 120956346138646) (lf 12013854883) (lf 12013854883)) (lf 8707854109071898132620) (lf 140754603065534) (lf 16912449590)) (node (node (lf 8707709976289488486540) (lf 17181179936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 68725987057741) (lf 3178841) (lf 139653412798566)))) (node (node (node (node (lf 1335443) (lf 1035953265466703968) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 103365904662576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1859747) (lf 3375473)) (node (node (lf 5435957261) (lf 13959454800) (lf 5435957261) (lf 5435957261)) (lf 855787295844221098) (lf 15906676941) (lf 1035945571099918422)) (node (node (lf 6241624091) (lf 1153018271159943182) (lf 6241624091) (lf 6241624091)) (lf 8486430125394151096454) (lf 8523800631) (lf 8486340039101441851438)) (node (node (lf 2751782949) (lf 17181130778) (lf 2751782949) (lf 2751782949)) (lf 114912858316945) (lf 3326223) (lf 918836586081779770))) (node (node (node (lf 1187975) (lf 1022431474152505358) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 8560226100085774745656) (lf 12550840499) (lf 12550840499)) (lf 1044962122311188646) (lf 3416479)) (node (node (lf 1269907) (lf 6493974566855176880140) (lf 1269907) (lf 1269907)) (lf 139100906021045) (lf 17114718439) (lf 10603986974)) (node (node (lf 34636696838159) (lf 6789122477532624715798) (lf 34636696838159) (lf 34636696838159)) (lf 15638012103) (lf 141303956054201) (lf 8486430111093989425198)) (node (node (lf 12416589993) (lf 7010591498306157215776) (lf 12416589993) (lf 12416589993)) (lf 48934106488855) (lf 3424565) (lf 139651667968076))) (node (node (node (lf 13624254603) (lf 1022425977802244128) (lf 13624254603) (lf 13624254603)) (node (lf 12148170917) (lf 127555966140476) (lf 12148170917) (lf 12148170917)) (lf 1117020815994978472) (lf 810743599498428462)) (node (node (lf 963857191877664902) (lf 8560136003903971360780) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216672799) (lf 974947) (lf 11543167020)) (node (node (lf 2214846481) (lf 103364159832086) (lf 2214846481) (lf 2214846481)) (lf 44535388872717) (lf 141304224522429) (lf 12080513076)) (node (node (lf 33538393350181) (lf 8117450185926272122912) (lf 33538393350181) (lf 33538393350181)) (lf 16711885015) (lf 3342661) (lf 917600))) (node (node (node (lf 81605370651179753903570950) (lf 1022420481854636088) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 136901614280857) (lf 118760544075846) (lf 136901614280857) (lf 136901614280857)) (lf 1958059) (lf 14362402902)) (node (node (lf 14563942553) (lf 82472901722126) (lf 14563942553) (lf 14563942553)) (lf 11953832472922519257092) (lf 7852564533) (lf 1135001672419639340)) (node (node (lf 55528894341157) (lf 6493974574551758274586) (lf 55528894341157) (lf 55528894341157)) (lf 44535523106831) (lf 141304291885304) (lf 117654187327542)) (node (node (lf 26941189349391) (lf 1153018272636338212) (lf 26941189349391) (lf 26941189349391)) (lf 1810637) (lf 3408225) (lf 138555109113976)))) (node (node (node (node (lf 106501) (lf 1022405085738827788) (lf 106501) (lf 106501)) (node (lf 11215841098488869093392) (lf 7674728336952530599984) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 107598678076773038304280612) (lf 3482023)) (node (node (lf 9731956877) (lf 15235481688) (lf 9731956877) (lf 9731956877)) (lf 855786745484361882) (lf 15906480301) (lf 139647037456480)) (node (node (lf 6241624077) (lf 1153025967741452302) (lf 6241624077) (lf 6241624077)) (lf 1646665) (lf 2039929) (lf 11677728814)) (node (node (lf 3288670245) (lf 6936723457217891975200) (lf 3288670245) (lf 3288670245)) (lf 114912791167120) (lf 3391773) (lf 963872582355566650))) (node (node (node (lf 1253521) (lf 15234940950) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 1153042463234687032) (lf 12550824083) (lf 12550824083)) (lf 66527500755045) (lf 3539325)) (node (node (lf 12013756563) (lf 8560009903114404757516) (lf 12013756563) (lf 12013756563)) (lf 138551150198964) (lf 17114718383) (lf 136350046027806)) (node (node (lf 105014166282395) (lf 7674566193072293806102) (lf 105014166282395) (lf 105014166282395)) (lf 15638143177) (lf 1153058410180837560) (lf 1035923578652721198)) (node (node (lf 3154485291) (lf 8560118000500578123808) (lf 3154485291) (lf 3154485291)) (lf 14497276054) (lf 3522871) (lf 13825343566))) (node (node (node (lf 13624369291) (lf 15235022880) (lf 13624369291) (lf 13624369291)) (node (lf 9002857885867424759972) (lf 8560226103384309628990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 892971) (lf 12080021509)) (node (node (lf 5972893719) (lf 1153029266142167052) (lf 5972893719) (lf 5972893719)) (lf 140200551866527) (lf 679987) (lf 112161729380396)) (node (node (lf 88521290481808) (lf 7674737329858134196246) (lf 88521290481808) (lf 88521290481808)) (lf 100344827885064449117683724) (lf 1139544861982818492) (lf 12482723894)) (node (node (lf 90673421238059478307651596) (lf 8117504229121800667168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1117012018962432152) (lf 3391821) (lf 126459138850916))) (node (node (node (lf 6420178585566483398790) (lf 1022435875286089788) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 136351858360472) (lf 118761215164496) (lf 136351858360472) (lf 136351858360472)) (lf 1071986468854513834) (lf 927853682484691020)) (node (node (lf 10671579283) (lf 6125039686479826386958) (lf 10671579283) (lf 10671579283)) (lf 125907840344261) (lf 16980549861) (lf 7600869301964008489006)) (node (node (lf 810742502202319010) (lf 96767358402586) (lf 810742502202319010) (lf 810742502202319010)) (lf 12322920480632667160590) (lf 17249042680) (lf 139646433230902)) (node (node (lf 34637770711055) (lf 7674638259462424887334) (lf 34637770711055) (lf 34637770711055)) (lf 53332555800609) (lf 3391845) (lf 8412643151291691417676))))))
set_option maxRecDepth 524288 in
private def p16400 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x114231bc1c3051918b625e856a810b028c042438588ea0e12315ca410a422a2a313c2ef063109f613e860684e3038413841f7896a07da22dc54508b518962088b44802b002c00a45ab843a16aa311c0ef159d10ae28c842a89b30ab426c439d85960e7230fc4ad152512ae20784aa8c3b152454f461589522b7a309c2c715a917ee2a385fa8c0b014c31242898a920a2220ec40d08390bde01182f680cf007c03340cb804e032a066c0270199032601380c880eb009403a4077804a01da0c4c02903110be601182f88bff152454d430b80560c2a184c02b0611159e2a38566885b103c216459f8c6e167a2efc6370bbd17f631b85fe89c3190c27045d98c8618122d2c6150b49164e30a85928bab18542ec45a38c4e168a2cdc6270b3516fe2ea85be8b4317f42d046018c3e184a2f9c61f0c39176e316862a8b6f18b42db45d78c5a18022e9c5d30bad16d62e985da8b1b17cc2da44e18c46138201ac58d0069162e2c580348b9f173c2ea864d0ac92bee2a38afa850b1524142428d8a920a32143c549050d0a2e2a4828a8a9b15142a645558a8a15522a9c5450aa5107e206841e95f300bc598446583521192563c0a9158d2b2e0198aca95df072c5774a97805e2be2462c4b115d1079e02981e6831700c40c5418f8062063a0c9c03103250c660198318863b00cc18e431780660c5a18ac03306290c6e019831a887300cc54b4191806206420b9c41702e50bce20a82f2810700b40414087805a021a21bc4130871034e01780d281ab00bc06a40d9805e036206bc02f01ad0216016808480ff00b403f4081805a0202068c02f01a1108e2088422884b10442124435882610da219c4130869109e209843283b71044213418d806206320ebc1db03ae23125a3c7f30e4e08743764a45863210542744a09948a10a450444ab895610b25a2c41708f6060c0f64b2f923e07ec506434d89fa0f5c29f4015802a0d345974b4381ee05a25a0c4fd09d118d636081590fb5171620784af0a3617122fbc5f70c6917160c3842c8b0f161c2e24b3f8b5a08022a7c5450a9d16a630f85a8967b0c1c44945518a8a154254fc1c3153d179e30f85e690df090427446038a92070c16382848b73091c301861f0b7118260cb886e8bcb182431685e496770f5c1de4b398c3e180a59bc6af05ae1d7a59ac0eb009518c62f785998c621662599c3070f611a1e1db86868b2b16d42f98594966303b40684b2f86320e2a2ddc62d0b752cb630585ca8b1302bc0b443d587aa00d42c485f0965700b410c4b2987ae0efa593c4bd0ae12c961f9815908112c8e17783ae964302bc0b38047073d2c7e2a482cb0bf52c5628e8b1495a70fe456945eb8c5a17aa2f4c5fd0bd12c762ea85ce95b316f4305c61f0c1511a62348ad90b952b5e2a482cb15ad2c6e55986329633012411645f78c6e17da56ec40f15b92c5e28984ab0ac52c56063826a88570c1c2154b1387e2124c0328ab096230d1c1fb83e8961b2c3414e83e9047a08fc5794b0f8b1200d2586c47d07d1170631385c08b4f06d422a45878b0e169a585c4a50ac5184e309846895e308f411f8af107d516062c0863496130e442644b07839e11fa582c07d070d2c0e180836a96030b7457fc4bf0ae115a62a3856883a30744084829c95fb010c023816095f712c42b445fb8a2e159a2c1c5830bf52b3601a8acd04e52be605d80d895ef129428b856284530b7c2b84227845201041134af5820a0faa1a4c34d06920072217c40f085d063620984170319183e2aa84690c66190c3074af386a22bc61a7801c95df0ae424e81ea95db2b8c3234aeb882a105c00e4ae98a2a158a2f0c61f0bc12b9e2638ae58c6a18dc30c4ad19532185a2d5c48715be131c2d586430c2d190625285658a8e15922d8cad10c8116162c285b08b5b16b4571c62d0c112b860e1820095bf06fc10e820084fb09f42344add860e10ba56dc0a904552b6630f861295af08d414241f788be119c26481f706f52b560e182350519158e2a3856295a714042ac4ad18c8618ca2d7c61f0b5d1196018818b09761192567c0b9018509c61388035159b170c2c4c6150b112b2e1778316959306a40b58182840f02b40b441ab806206ac103818a958f079403440b9817213a214bc237052d274e4e98323064227524e9c9d9064e274a562c4b9068a11fa561c0b701852b0617184bf05cd2afe05b80f101852af60e3849f068e11fa4f8c9f10986278a55dc41309d1079e0f38068957301a4035849f03d51896148810a88cb06a4018816b031d116e22d85550c66161c2e28623050a1194270445b88b6117c27082850c4a18b42e44ab789820e2a55ac0ff02060072559c6430b890e762a382350a2e0a34550856487330e64021839c95630e3c1a18360955f0e3c20441e189260782556c547059e12cc0e1856915420a22210c41108412aae1a383e88beb2a642fa4aa9818e04e2553c34b07c52a960be8aa388220c0421344d98a8e03ec1f984d90b0e18cc2a884cf09aa159c1438aa18c8a171e31b85c689b3151c2e28641050e13642b341e180ca078254fc23305092a761c784048c230d2c1f5427d8c6e184213dc27d008a09ea54dc23505152a66321864082cb14042af416382c600fc0b24a9785e20c7254ac3f907c52a4e1a1830706f1113e01f8045045911362268049089d) (q (ReplayFast.packedGroup 6 0x1a741e2838b0d262cf43444c218366060a41fc893113e0edc41f4c1f837609e260ec84d114a046c417c82f183702dc60cc05315d5305e07781688c4b010405680a70c493056020816898270cf4608c0b1073d303e27f855e981b12942858564971f141c5c74c0b88d611c410a4c0982de0902603c4990841301605a80c298070d2c1c34c01835a063a5ffc0b501ce035256fc50115bd2d8621b8b61084d1cae1ca83930e552ff60798ac2883b13bc20e4bfb805e00b40a94735820a2b1439a4bf9853a2fde23e83ea97eb02b45a14bf38a2e15925c5c413173d2cc65b385628857103c2154229897a08a2314c6290a452bd6063894295e317643194ad18c7617cc2624ac587d60d445784aa986260ef2552c49903dd2a8e1a1837893eb10ec262473595ea041423e829e8e2f11142914245848a107a38ac3fb02c91c461fc81648e1f104c562470995322c5a382c50515451c0e08286108e03159423182848dff11242a046fd860e231432485e706f11be624284c48da31294242839509891b3e21d821b098d1b2e252850b088a2b442b24657893e2e2a2f5c2d715510d261a4871e8273168409c44d382fa12640f5434989060d241f9854d09da1c92267c9f50c8d1076222841c86930d245a5848309ea13cc1dc870d0df608dc5f8872087730fcc156855286930d2424184fd07720fcc2a684f309ea1c0c18086fc895710f420e43b989061c0427e848307e60acc2a684f30e321c8455286cc8693195c1eb83c7090612941a486cf0da21b2c38084d3099e13cc15684fd078e1c4438a8b711662158c38b843b0c92191c30585eb09560ee413387048d97120c36546d18e1e0b2c38446cf9696133c25286d08693195c16283d7078e120c37f83490df21b3c1f7855305420a5c15981cb0d991b3e367870187e6154a367c2c505420a5c15981cb0d9d1be625287010dfa1454368c6f90bea158a1a4c6ff078e120c25283f30aa6153426784f3074e158c324864b0be6160c202838d07260ea41a486d08e5f041458846ff890613d4365c3f30a99195e1f986ca86930ea427e84111662125c21d852f03b6131405c823702da0e341c986570dfe0d241b546cb878e0e9c25285690c96160c37c86cb09fa120c2a9854d080a13cc27a838d07261cbc1d486d1166214cc54746d18e6a0d141b582b3093e1b42397c6fd046e1cbc5f8c41116811be61ca83ef08091b2e24183f30aa6153426784f309ea12942b2864b0b0613f41e38405072a0ab4159870f0e2a1be43658aa5893e2a925c7c499171d2b4656884c48de317140c3826b8c1a16fc135452f8a5e13a22cbc0d5017b02f4274438980a2027c034806b178a01fc1b9c34509821bc2004c00900020ddc03b83090b6a165a1b6c37308de0db21c2c38507112fbe25b857097db100c5454beb88aa2fa602283de97cf02c41d04be5807e0f7a5f1c0ab073d2ebe0228bae800f0324003818881eb03d40b44b4f868e2d3a5eec0f717ba2f86021816897bf12fc170856e8de3127c3784bdd81ee0f7a5edc4c315212f660248041073d2be605d8af897af02b4115804502d12f560538b4295cf120c5734bd388de11f40f54bd1893a140c2af41a18342008401380dd161d2f3e05f84e8979b0e041cf4bcb82da060a5e4c257018506a60d4818a978f014c0354bc580a2027c0404aa18aca2a841424bc38362060a573cae70a9927d62ed8524832f06640cb89f49783023c04689aa850303c412c8280809f013c03b4901813602444804bbf808e012413f4bbd808200fc13f46278662189a5ddc2a5055e1b625dcc7b3071e1efa5dbc4e505392ed62d885529767029c0374801871e20025d8c4ed0aa12ebe01f822a975b073c14f4ba9961e2ea25d5c4b30e812ea62f883d0974f127415c855a974b14542b34ba3891e154a069c0bb01a52e862858b94973f14242744b9d82ee13dc20f45fb85ae17ea5cdc5030ab52e660e381ee972f071c10a46f1838e11fa2e0c48f0de116ce2d985c104e5190e2838642972b15342d885669727141c2104805891e20125c8c0e701a12e3e0be84228de312443784ad98a36061c2e28ad904d12e3621d8432971714145524b89856213d42a844e189c218ca5c3c4ed16952e1623e81ee970708d41434191835a06425c0c0f504fd2dfe01f83a096fb03ec143458d8b1a15c25bdc17d0932076a26cc2d109b12de611b84e896ef19142c0854c96eb1224279854c80b7016c0434b7383960a5a5b8c44916612dbe54a846f15a52db625b856a880f0f2c2034b6b82c627425b4c43b060a109a5b3c5b10a9d0bbe177831495ab0fbc5a5838f15aa18f25b2c54f16360a1a5b1c4b7066a0cfc2134b61835e062a5afc0b904a2030a5aec15913dd0bde17b85d300692d6e24a84ff0ab10bfe24b82ff0841150e24a854296b3016403f46298b0218a2307c3430c1d2d5e07580d096ab06ec22a458d88ee0a6a2c5c58d0b152d4e02c80869663125c598464382fa097a315c62b15210c061fb8301075d150e27f842087b301141ec85430c8614fa581c49716052d4605d810a969f0fdc1f14b4d897e15aa5a5c3ef1693123c2a64b45892e1414598c3010841187e1c7861e8aab070c156855516360a2256fc49b07f6156256ac5830809183e2a281c3055a183a54fc1b908a12a6e05d80d095270284025464389f6) (ReplayFast.packedGroup 6 0x61c2d54cbf89061532270c40d09c22dd2188c23918ca0c4455a45c985522fca2ddc1870b9216ec1344c6f8882144457185db085a09842924b69868613145b4837895f32be430845ed98de17b265ec4411977184c59685c499732c6c1424af986262aa457c83c4996f061c2164b058a162c2a574c4a515d12a86209844d1155130616784b303862a8210ac07d09822c1423e8214996b12c43dd4cb38ae211d41f14cb188ee07ba631cc6118c60f8a657c1c3051531661538c58995b12043004cab82da13a2654c3e308ea15aa653c06d18d6015c1f44ca5820a0f92560c56d158215aa643c3e307ca11e41a88c86848f05d4123425384a613a2651c57f0ad932861df8147192332441f54c9f8afa157264ec10518d9326e2e486470e0132660a8814d00b2020a62ccc590c392c1e25f8b06945f0afc5174c97897e2af25dec2e1164d03d65de80f4992b31d45b04427896e109a649c5f30bf1076e24a81da914712fc451436f868e0dba648cc65191f11e42744c6584723192646cc4109d10a6e082829a991710ec17a842099130d0c300460f891e12d430745a5806200cc21b4189831216942ce4c8189463202286c1870c2910b625184410a1a10b2230c46106c121be00c801b10dd321e5e7810a98d3120422284c4971b0e4426245ad886631a421b4201840216b421644c78b5e17cc10084c7092706145c64173847207240b9414f8e2a053a0efc0650926077a642c957025a246a641c1cb046e0ad414e4b73856a2dca584c4a71611320622084c697ef2fdc562829c98ff11dc2b84bad85ba2eb263ec89100a607c263dc0a900dd31e625484c698ef11242194c7580660c4400e4c7388ea0faa30bc0ab14ed17662ec861698e300bc0168150816302c4116429f97ee2b1414f4c6f8c1610ba582c4c1160931b60e782db053d31ae029806c98d30cdc22b4c678b5e16f25fcc10517f1039e07380d698cb08ec57983ea98c70d4400e4c61869e0f8a62fc27f04bd05ce0bc8172981b11142678c0c967f061c59f8c3298bb0cdc18a4c5b802607244484b6796ce1592619c43d0b8930ae13785110a492dde2418b7697230c846194a45806629122e7c5170b9d249e285892690c711b443140098122002205ac0b517211bf625886fc97d70cfc5f546f18a361bc21ecc04707b116ae25485aa97e708d462d4bc1896e2d82127c4a517e50136048804c83c702a40f141b38366093a312c46d0c491076240841c90db11b4436442b895a10aa5bdc0911781240604e89008b83120c2e04b7189f62dc2180c5050601184e2a486128e2b014461545078a0e2dea198c49b0e290bbe19882ee88cb05ac2324acb86622b2a2e7c2cb0b9e2b5a62dc1c105960a125bbcb7717e5310611d8c4098b32c7431f855097370aec5cd4c5788b2117c5504c55868e0f8a0f1c1b103c608b2629c0ab00dd2e4e282842482ff05fc5c9818098a313ec2114c4f815229da626c0a316b1312e0558369178d3126235847703d5311e0578b42988b02940414c43815e0e82620c239003906a60b581a8987f0d0c1ae4ae595ca13225f2c0ef02bd085e0218be48423085c23b8210981f12546074b318c8a171c5c145f589ea2cc2255c481095517ae58585f5081516862fd85eb0b42192a53bc05300d1249e2768b3080c3073403045f1924e29fc1bb8a7687a72c3c2f883d28e0b113424b8704982b011460a432780460c9c58741f3866a012a0d1c0ab034507a60f4847103e5301e19f83de830705fc6038182987b029c03540d38276034a61dc0bb01a930e605a80d48adf12f42b7433b86760f7a61bc16d048130d606184fd017130ce01582ed05ed093e1278182986312e42194c2f84b22afa02ac05500ae11fa027c133009d019e0a48b58809b01341ab8066985b14042ae4c2b813e01a2610c0a700952f4619d83a0841b0aec5e84205840a083423f4b37808a011c2188454913706ec0d98422912307ac0f880a900d5218e23d8411082e21b403580410152060c0f54847908e043c4314847908e100c422484d910a043c426486d88f621b2168c2d10f261dc416486c285a32cdc16582d10d5921de3c382cb0ed120de046883690db07c45e181ee8fbf130c42c460988821f7a197c32f11220c9c44d419d833a1824436407f813e014403f485d893a138c42e83f90abd209643b811910492f0e208841717852f860238be0980b02b460b48a385c215c2445c0ef014e05a2431c87d080621fa0d1c36900d506760d1819d10c50cbe197832b111509fe078827e9033002c01b806a84b7096c40c483380520094419489f90be2264201889e8d97228c088884a8c63120436543cf819618c41e747eb887a1faa40dc0e71809205e2088413102d206620884171841205e40c8817088a206a40cc43f08822062614c26f0ed120f601580271079309e1fd83a091431044209844c90f7155c455452191562284290887a984b110422287de80f701ec1c34c1d82b21af243cc413082e063a432c00d0072030a42ec8490ba7155c45442f986762f941cf4035806a174c17c484988f20f8a420c6450b8e0a1a415c865083621e240ec81d10ba20ac0868bfd10912076420881f02222ff440e4841823604545fe8840914b22940888c1c9847162c10f439b81560e6a59ec10301fe2baa34ec47308f2104c017802d0066))) (q (q (ReplayFast.packedGroup 6 0x324226dc51b0b7510362068cac89af18cc2a9445b89b6134426b84dd08b50a260e1828888a7104c208845295af0b2c12747018906153a219c5170e010bc621b843305e23172256c0f9195d0e5e2568adc80f70e5c03d45a3886e168c21946159636140a249c4a90906153431d85af043a18542498ae695a715fc5b64aab888a10fc3f44aa998e615c22ffcb6d0bfd1c3e253870e949b0cdc18b45f787e617dc592417582ea1dc2517c43b060a109a2fbc5f716e9101e0ac8406862712e41898cc5028a0e2a448c2cf05aa1d7a3f3c3ed16e91c3e2228b8c8d93041455542cd893e0daa144c2cd051117b623e8890877717b41dd460f887a1b222ffc44d152115a625285688b730fd430745ad861e2d822d4c51715ad168e19b81b508ad166e0d4817b0b5914a6241842d15e21532267c50b099e2c12292c4fd0a7d0e0e25e8382891b01645a8446180b2042a211cafd1885107e496812d12e90dfe2b9862c86c717dc2a643618a16158a180c5e706fd001e2cd85a3000d07960f28c4e8457028c115423185722c220f0c0ef158505d60ba87fb0aa21e4c1808ad30eba08c41fc851f03c21f9c2be8b5a86030fe415b831084fb09f42e24247802200fc06141e189de1064280851f0a520784377857d174d0786157848c82eb13b42a585510f26147c3fa8577090605d40f086ef0396127c180854d048e18ec3e2860b0e1e1fbc2208cb70b720dcc394430187e61f72123c7f5090613b42a686390b6e18ec2f987f503c21bbc24182470c061f720f0c2b30fea120c276854f0c72176c0ba851103c2148c1e383010fce0fdc31c85db0fea05d40f08b9b0eba1424288863b16722fca0f0c43b168a14a20bac7f5090613b43db83f5169218ec2f085a90be61f741ca841f0dde0acc032836106c6108c23382f5087614a40f081751725107e20f87b688471184262441f89da0fd45a486390bb616dc31d8b390aa21e4c2888247173614943ae826d046e142415a825f0c8605d420f87e6848f13b421d8529163e12642828ad30eba108c11882b1048d154612487dd0aa2147c589857904921fec156828315a628ba2a8c24916261fec3fa8483055a13b41f985510c7617cc28f8579050617fc07c8b110c221edc1cc87c5072a29343018b1f058117fe1248b130ff61fd424182ad09da0fcc2a88633156618e42ed863b0be608d428885ff050e070463786ef0fde2c7c2918603078e0f2c3e28aa90fa12c7e21d8b8f0a512c4e1fc8249163e1bbc3ee8b2d0b9617845ce87b716262a9c3e24b9d8a3e15f456f4b2d84922c7c37781c105522a842ff4b1f8492147c58f827b15a6147c2be8a40963f15f45b54aa181f23322517c27b145d16e62088aa080130c8c00441b38a2a33020b6c16d036512362468b9d02ee16e2584c49d02c92bce2e48b2d196d16ee11a85bb0b9111a60e184690b912b4e137875c94cf0564039890693a30e3c61f489b82b22742326cb1b0b9118c611a82c916f9180e25383930989034605e80d08b9308d430145298fce11143fa450383860a12275c48516110fa6253839318d10c4654a827f88de0592124cb1f0c6209fc12484eb0ac2147c18842498a3e09fc12485030ac218c4188c3f9193d092618886450b8e1724369823504de0922188c63104fe127428f85610a0215f42ad427f95a609fc3e78cd50c8a171c2e486ed0cfa191c2ed86310a220c4427787e5171e0fa421d826d0a520f2c3ed431184fe1f3c32285c70b921bb433e8cd50c8e176c31885110fb60f2c293826d07d21f9438b87f284ff335428486450b8e1724376867d0c62147c18884ef0fca12641f4889b04fd0c4628f85610af2335428486450b8e1724376867d0c8e176c31882cb0a220a0c606826d07d21f945798523078e316c3268a670622113262dc6470bb6148c1e385090cfa32841734af3888a1fca1f4c17d0a0e126432b82fd0c86316c11d8c41075a2bcc0e68c7d07d130362ed85110a4a10ec5c787e5181a1fca66ac2350eb609bc278824899a70e5424284c899a312942624abd882612ec55e4c8b82321022551c38f15450f3e06f83ce86bf1314645835e8d9f2e3c36784d28493191c2db82a50491332e0f581ef02f20074579805307d132262478c8898570d041f14ad3855a2b4a5f9c5db08392e6e2788c2a8fff0eb4283441d883a1c5c17a83c7075d1c5e277871689170e4c1ca87fe883f13bc245841e96d712745cd464d8c6a2daa318c63105420b2c11a861101f21934143463185420b2c11a851117e62b4c62b863119a212c42b286490c8a192c2f085c70b062e0c07c8b110f6a0e3c6654cd185422b4c31887c2999b0f2c2024ccb87e2332c5584bf38c620a843ed8ad38a2213b456b46318ac2147c31884ef17e615f456982bb199a1b92569c51f0ac215f45f9863109e21b4c24e8ad2999f11042154ccd87f22d6a664c3f907c9326e1fc8aa68c630a8416582350a22326c2db863104de0922318c3f917e60b2c2b0851f199215f456f8ad316b6127437286e90c621b7a665c10d081133265f9875305761b8a5f9c2a117e6193658e864d163d18c61ca8630998f11bc1f14cc586260f122e7c1c10b9d3306258856495af08d41658c570a9e2b5c66045cf894a173a552c1cb15490c4655d83110779330e639856a9983315c5b34ad78c66118c5598ad68b57) (ReplayFast.packedGroup 6 0x194c34f838f07e2079a007c67903ca003c5a7830907e2193a007c1e5092a003c2064137805a04da007c67903ca003c200830882cf059c2008033005a00bc47883771279059e019802d005e23d44b0413789b22412007c679007200dc017816102b224fc5a78167001e19e40f28033025a04dc57d864b0b06102c1e383c10a1e1a020b3c02d1249003e33c81e508ee003c016803d06a60e3c1818925071e079c1a9802f02ce25741ad88191161133e0cc858b099d059e1c781e706a600e401b812d103214141ad816713a9141601c803702ce22e20f3c02d005e151a0f2c4770cf2003c01e86510d1614143478069060619fc3288039006e058440c815907e222ec4ef835713ad01a601b800d00160d1c24d83e706de0cc40f281e702162bbc03445058bd219142c083f316e911de33c850508ee1754328866109ea17a432285811696164c33f45e98bf6198a2eac5050cf20fcc184454792ca248c26cc039006e00cc2ea44778cf2141423b83ef09b20c2432844d98a0a11dc33c83ef0a8e00e401b8033005a00bc26c838f12ca248c2eac16713b511de2a386790a0a11dc32884d989b219aa23bc547001a002c23b864f068e21ca2c9c3471605151e11b8411173d1416432867d001a002c282810b1991143e1db8a7488ef19e401c8037061211dc0b3840c8a0b0adc60744ff876e17c2275c033005e04b4268c96306ee259a24ac039006e059a23bc02d005e1004492812d12cd1036019802d13c2241c1bb89dc87030ff44f04309806600b453c40778bd21882002c5930baa01dc002830881030e04040435f8176051c302435d846e2e2a174c043008211520fbc6b50d7a129c35883430722121426886c30a8e1bf446286bb0c92179c2f9835d16d212ec35482e903ee103423b86b886bb1af435884850722129c36188c50c9217cc262843b0bc20d0c35f85770e1e1ae424a84ff0a860d7c17a835d07da303c27582b900ca1a9a275c6af0aa21ab2268c6bd0d6a13ac26886b689d718ec31786b50d7a1adc27586b910e21b042b986bf0a1e0f2c38b44eb8d6a1adc2fc86bd0722104428284eb0d5e316c30044eb8d6a17e435b86bd072213ac300c6bf07e23332275c4850ae61adc36084d10c760ee2268c485145d0ba635486af0386152435e86b1090a0d0c25386c305d223141678649110e180223bc48507220d0c27d8411094e316c36185470dfa231435d86490c8a2da42f085e70be61604235847709d607dc1af821b043a180403186a709a207bc15c82a10e021b0262dc4850ae61adc3608b790d5613d45a5863b145f179c517861f0d752da625385f30bce0e445b44a2f872a179c2f98603145e314e1a184a706f1005602c801496c313f45b04b358a120ad412f40cb81be032a2c3c02f1669077e0df82a903be161c2e44a1989ea32fa4fbca1911a207744fb4c438ab2127415e4bcd830e0e5a50fc359143d2dde11984c0958f2c2c493c5b1197d21f625282d716ed21ce08583e690e313cc5a5484586c216c45c3424b84961842411c82306e1210e1e5850f0a4d20de2418552906b04cc4a14823868a0e7a10cc031005a11f423a82188d9702941998bcc899f07ec10f4245875613a20cac445094a12242858b0b0c92249c2678b39048906260ca818910bd0656077808902d106260c48093105906260c48837005a306c04d8189032a20dc563887d021e21120c4c08d107206240168c1a8b330cf4621418980a2068c36540c9831203220cac099013620d40ca887100a2208c0d18872819b166406648238132065441a802d0222306c42140678146019a0cac0990126208a0c6c195031a067241bc09b106d0f3e0508168816702cc1e74c51836a114240bc8170fb122ae057839e870f11cc23c8386913b1044209845090eb22ac43a889c912700e40b440e991320ddc44940d381d2034a60cc02f01763062621c41108262a7a447c88f187f0eb442443c1805e00cc1e0433b81e60cea606c36918a516260778588972700b45c94af1882610545784bf3867a1142033c20b00cd2ede2ab82c0958f01445634ba785961c3241ac08d013220d25cec02d00620862595c0c100391fe63fc803108e611ec16d8b2b0ff3139c3fc4b9b89ce138c2dd4b93882e105402c80b700392d261488460911b0a4415f4851911a1fd2214c85710a210a44304aeb81e22d223fcc10118d906de0db80b0820303f40808aea82eb05d43fc4b8d8f260b1c3b848538822105c4294a4d88261054526488d8e5208743774875898621d2429c1b103011f7e43087df10a521a6434841b111922d645a897d022a230245ac111023622d25b0c3d70a752d2612c82788bcb187c2f2842a95a3123c276844115a22d22009c10b0026318a53cca8112520ddc53c4b5b950e29ec1bb892c95fb0d2c57e436189620d825a8c4b70b49276e09689db06ee277a47ac37711e92cb66308ab507c92c7e1588700894331dc2504b13805e00cc1e24af998ee126422481a918a116de5758b9e8abf041455444f7876e25d20f9c03303e50c4e24e855e85472c54633820284970d2c1898af882ef191c2db8233054613dc0bb824a84d709ac2174b05893a0ae40e58bb70abd1c26384863295fb12f41c54af186660c62573c4d50a9d0e5e28c839695bb15fc5ef43518a1211e41a88c8c8b77323c1f544dd8a12)) (q (ReplayFast.packedGroup 6 0x14440c8c1b03ed026e23d846d03da097440e409781c22b32026cbf50a860f7429b83db0a6613f40ea832b009a0f945a783e300be11bc2f6404d98720ea460881b10dd6078c0c1809b012e21e420a8413111e0cbc1b682430e1e0c54011804d1132122c3528825088e038458785c304e51cb6236847b03e10cae2a183dd10921a2a01ac39903122294195848b105621a407080348657062441388670e5a0caa345c68b18691d0e0ac89de8107030c40d80110106052a245c48b1022122c1c88802813f027c3a1476188da11ec0f746eb81e602e45e482448d8f002c08546a58d4a1b1c46b811d11d11b1e08c811b14a51a9645f89c9023e27a232cc5010afd17462378b848b4f11ac6584335866a0c6a015c08d005626aa222c5b5088a27b22a1c57f041a2174280842981e62b3a0fbc14b013d00d6447811b06aa00d2026c88f085220c442c8857009a207a04fc09f03ed03260648720887b1964375433f94be28dc131896885ef1d8c1ca876885db1e2c21e878885b314cc60341db8a66076a076c0ed1875076e19f85a6813b150c19f81da811b023404e41a1804e069413181a10ba20b62015c02b13a627644ea89df117226e449f82ed06b6069406e82f6805700ac013895e8c131a9430487e281632f64058444f889e1b1a01ac03510411d0e2da81f6811b0264046409d811a027404a88b88d8f085c58c83de864f1b1c5424319852a13a204fc1290632027c26183268d8f100454644cd899a26ba362c393072a1eaa222c4450d8e1104362460f84c6099c4ce4445888a183a396c0db01c22532354c41510dd1a9622287ea813f1a9447e4051813e01443548bc4864f263c09389668343037419381a113351c3e013870e8e5705bc00e41db88aa11340da81da89970264265471784c224d2330c66109951c4e093812f13111336266894a8cc30274330408180b2020220dc9a7098626fa195c88f112a0d6c01ac02108360cac01a470f805200944794183978606c465581828e03100c51440a3861e2f0204dc02d0145025e044808b005a012a049cb270af50236046809301362332046c8b7012e26aa045c08d0116025c04888ac811722e40458902811b024c04d808d115d13360968914863304a418c44cb96f6240448941f783ee1aca22cc4cd08b2132a37ac8230741196610e87248cab196410e86548dcb26444f1812712d51b7e1c887ba8b6706942d9821e8cc71cac331872c8cc3023c48140038006198436f4003843a000c1c8871a8d53228c04146a181321a82352c12d12e51a8604789088d3f1b8c10e871e84e7309413946918a820f741eb80d48933001c3944421893213ec210468f893a30f40f6468b84aa09122dec1470169095e284825709d106ae014802511fd05ae0b581aa800307ec00041298b6a04a409388f68b6b25ec094890683b307642da88eb06aa237a2dac35706b229ba0ecca6b11ca0d6c54141d793ee075c0ec458f83ea0b8a151c187060e0a8a248c251157d10ce4f5811f11810a1615581c109222b9c14243218f22184c3b7430195662a6411a82cb0865094e2848252854701cc25a8b15054616f4233830081670cb4059430b867a0e7a026c32105da0ddc026830b0b6a163a0d7c4f5118a16c45a54195835206bc0ca4129825220d218cc8f912ee04b449741d383a611fa00cca4500320c62342c903134607ec4d5468188da156233fc5170a2614543bc4661872a1982051c0a3009519e65fd8153152605320e9c17103a6004412040eb806206bc02540d181d603420efc21d03bd19ae5f68a868cc71d041c887328cc30e4437a41dd83ba106c37246579302264426189988ca711c42358b9c859f008c010801f1185006e00d87a70efe0b1c3a1401b80361c4c16a876080370b3c165870a8033006400d82408ca324cc09688fa8bff13d415385a88baf0a945bb45a182b216822c8c34f06a1149e61f83ae85332cc456b4279807e09e207ec23f01fa0a62277c26f0a22149a20ec3f9041910660238b7e87d3249c574419584be08e40c540c9888a13bc20c851f01921c9c2bf83e90e52142c0ca8b0b0df6192432386450a122ce42ed85810fce10721f4c51f0bfd032664d871b0e3e0fa430d85db0bae14041fc841d0a221c1a003c891174e1c1a001c7b3043a1c62000c199000e164403a800100060322327c40519261312318c21d18f10bf617e8b2a8c432824529460589062ed4574460181f218422fbc053021517a62158aed1189175618389208abf0b542af4137855a04da2c9c49903960ad4641817d0cae31f22c5c58b0b26288c1ab8a208b270d6c50f458b919e23341aa88ca8abf061c2af41d991b207644fc455f872e2bb40d94547842e2f421e0c4f3078115161c88c528a530cf444e42f188ea0bc2287c4f5163d01ee1a2807a8a0b13b429444db858e136a040c0a50101138611b8b3489b30b7c2af44778a122de212fc50904bd0f062a284e0871f128c59f43098a8a3222181c4f518b10a260118b9083cf27bc53281311259079615982b10da5059e1568630801f00b40198385001d04de07d828880d325c4495812d13d5003e00786910ca61a7c03486a503ca1a141a3813716061a8209bc00f0d3e194c34880690d4a00e401b81610bee05641f9813702cd07961c783ef03cd01a600781e500d21a120f2c00f0d22) (ReplayFast.packedGroup 6 0x13f43bf801b0b2d1dfe5a1821709fa02840208bf501ee084443c859686230fe4188477d80221f5a3bcca1d12b6247c519802b1419156e12c87d684ff0fe413f41358a02156a095c135025627323b0c259177103ae19b8b3701d51d0630487e115561fc239bc76104ae07a2293c4e30a4d1cae023803f073d1c4e33589ee8e1f138c2a04135825604d2099c91d131204cc4ac412b82561c4c499470589062012298c53109d104ae095812712b104be532812f12e904b648e8959025a273237bc57514b11b563ed82b105661b5236ec6f705660ab436e46f78dee0aa43d246df8236272a072c0df01ca24da369c0230042266a070c0e101b6253a09ac97b026a250a13fc27f07cd126e5888ca6886710cc08c811d11d50dbe24d836e8d8f0d1c1a583988a5714ac27440ab81562f1a33fc0dd12810ce633f856685e70ce419982f28d8b158c58b84b109661cda238c4ed1741084e238821280a7218c029886c8cc3145428b8776873b1e1c3ee87d70dc612940e0839d0ed10e061c086608d4b0414586468b97760aa4369468189ea2d92328c651151d0abe3ed82b10ea509de27e83ae809709dc02541e583ca1bb4157875a85f30be436c82b30f21198633089e68cdf1c3415687268cc32a042018a88802702dc009440187e60fc43da438188020e044f2440187fe100453f46558fb60acc371465193de0ffc54546318c621f62153c7db0f0e0a9c3a946318ed215443c34001924a289451a8a0f0002259a312c7a70aa21dfa301c78d0bdb15443b644db84de136a00dc01b1111173e01680330709170e3a085c90ef916d616f856c8b370fcc5c4404b84ea012a2c5c2cb0ec915861d481d90f5d157643b87dc8a870e9c29e42418482150a2a3c9ef132e04442a1c3a7151d14f65478a87080227ba26ec9e712de04b449444cf89062b9441b420b84162ada265cb2f03f207f448844c784b2289a261c23d04720af224ccc750789001e0038b8d0931094e1298c36825304a432885b486af0e9c1ab4383868a0e0a20fc41f13dd06a664289c6832306440d4412981f204a2245c4870c61113e2418602888f2c4c26e44458952131a0bec17d0b35109601484ce8843128c568435b8a1232821acc4e30d010d5e1f184790341087e2ca821e86ab0a4c08084e8848327bc08d88ec844b2a1c5ed8a2a8447088c54088e706ae29b2111c22311ba0d54471422386b20d6c53441f7844a088c02541eb942e295c2618a4a835306a40c9823904bd0276223809d03ed05c661b824102e207aa12cc6c504b1106e0198c31061e1caa1eec6e30f0e173c3b4436b86d627ba1b8c0a516b10dae4cb812712e90d4645a89eb11d604344ca40138d8e004a008c3a7002232a21a7c4fd0a790cfe27c855a86770cbc28082be865f310c15f432782922d4a18fc371135d0be615482ad0dd90b6611e801c85470b4c15142cf9382251c13289a4854b132c330427384ce0994519426192b62524130895284bb008c01089fa84b31b7c3d7422d89f21572042c20b010907de45c811f138907ce4f58a55021e26520edc11b116506861d581b0831b234447784c311c9035601e803907bd027e4f889b2811b11dc21440838106023408e8420811b22dc08f89ac810728544d4811b11910136143803596360ee2008c011074e2a9a015c0dd00010046026802b00222d3c635401181e6004401a8b6307bd00d60798c39009a00ac38a801117aa052c04683a7010600d45a284450c12295c087811d132502361d383a90756004417c808d045a06c2046c3ab03ee020e0798c39009a00ac38a801105f201bc5d98c7b05d2027a01ac1db0e0900ae008802b065e004401583a901a900ae04680830a1207dc19a825904ba00ac07380f3074e0ea4008854702c6013413982a507be113c212803d03621f7c41e8879033a00d2015c01100560ea41d380d586760db204ec11d02362352015c02b011b03cc008821704e607cc16c842701060e9c1d4850917ba15fc04e86090d4900ae041850901e60b641d4825d084a09640088217168609541ef803d04e607cc06083a70a8e0134227802b05c20354274818d0fbe20f401a402b809a004422780830a1203cc16c83a904ba109412c821716860f7c18f827303e6109c1d38547024a158461c8c9903ea02341678609067e0c9c4e7802b083625140d089b0867f1da43dd87af07220cfa041c3ab074e020c0b1881d0851020e40d80f31586004410b834f029a0b84041434f80222f72116c46d08f20daa008cb4f002103f607e80d4802314cc026822d00da004463d8bb30e2a31ac1cc83dd01aa027a116c39907ba01341d483a707f602dc56183e3069e11e402f835108ee042c01d8037114608b432a858b0cdd111e4ef8a4902322382210c119119d0fee1d383e48003099400043719296049c4bf432f87f615fa195c6af055a1b0218ac6af02b21e1a152c53317d509ce0248be8809b0e9c02641b1836209120fbc413157606c612a8428809b2a9c026409b854a0ac43c8404d8a8614cc02683a908410136026854307ba0f6c27e83a90362026c5a180a703061a2c236847b0c4a078e12e81ec83630e645f1849f03060dc423c868a813721242a184fd009a026c3758bd307c5027e0a5809e830707a43b086ea8137150c1ee8c3907520134299868b08da11e43ef836b0136)))) (q (q (q (ReplayFast.packedGroup 6 0x1f143fd87ef17120c1c1bf44ad87da0fc41f987b50f9e1b241b0422984520afc25c43618ff61c9c1b08790861f18ec31985e715322acc25987290f260c3c11984ac8973026c1728007148512ce28a88c50ac612cc38d437f8c7618cc2f38a99174a0c3e3e28729096a2a8c58887b6845315ec11484d485ab0b543fd422984520f7452c82b10cf908a6209828f1681006664d801881531fa40c3872281472d4425e834b08fe07241f580a31569006600c83ed154d0066187801901521d643ad874504522ef43a486fb055a172458d8bb0815302a404d82bf003205be2bf8a5881530c3c00c82df0151014e1f982ad04a6172200cc30f00a613f45de8229097a15c41bf8b4f0c22052457e8c0315e20ccc0b7801880a70c3c5a7822906fe0afc25e85710c2203fc029814915fa300c19980ab17ce07a461b8b408943142c2768ac6891723942ab88e08897026c3a482ad0eb5102651583cd94222904496802b12e90f260d3840508120f241e6815d18450c3e64d8611020a15ec17fc2bf048f091c3a4875b055a2962123c2bf013629620e9c4fb08960bfa0b7c4b90b4a18441a5814907160c3c55a8b4103a605bc250406f80da091c0374171888205c2216cb2306390b5639382d50edd0fd6158875087bb04145628bf887b7123c3d940c98e460324392431385420c4c34541b3908206ca1b0c5150bad0d26276852286072dd43c442f18a2a14643f742a78ede157c3f6426d969e1ed2127c3610b622ec210bcb8f0e9107f62d48766807f19142c083488037093c26c801b193600fa00dc7c703fa006c3ec87d70f761f542538ccf08822d3c57182590f5e186c37c401b849e07f401f801b0ae613e4451853b0a7e10ec3c3857304da15b416287690e3e1f5411a8ad883fb093c01f8c9b03632d4428083f9152a2aec596816f05e105c665b85d9091502a62bf856e807f00fc26c824e807f00fc3ed40838bb2131201fc787049e2d3c382803f01061f645698add055a13b42a786331566170c15684ed0a9e18cc559863b0be6182c31c80a909862a9c30883ed01f205c411a870b0ef6155421681f9190105c665782870e1631bc39f40a9815217243bb8ccf0ef502a639d8ccf0e7d020e1568b4f0e0a14244518171010615c416280a9163a18fc2a983ed07ea0f8c34185908107228c156847501060f8c58e87d707da06c20b8c22f046a19941ee40a98a12140c143865b01f231941ee408388ea11cc1f58b4101f208bc657871e807f093c01f87d9054e15fc5ef8b6d042d00fe05482bf11460fb41f283e303fa03fc081846f08fa2b0c01f80ef175e30dc55c808302e20e72054c75311461e1c3ed871f01520c0a127c24f0fb909fe082827e86ab14343ea424f849e0d540828cc886ab1f5c12783db06aa08dc0828c9d162218442bd8227073a0e6426343558cc2093c082861116220f6c36a835489ab04145fd873487b7093c08283db16221844641866106a90d6627e853f0a7606ec5754355996a1f6c3a987050be90aa62428b6884ef17243b4424f8f0e09dc12784da84ef093c3ec82490ed1093e127850104ee0fe415442778fba093c13b841d06b109de12783550aba1984280801b19360fe465a82770aca0bd417786490c8a223c2f385c7086e1f5c3e387690f761f545c1830701f2151458887ae886f12ec5a080b9181210da1aac55d0cc20d542b286450b8e1c7c2e4861d0e8d130e39985c90ee90bf627987d2849f1f7426182c5049e1e8c3ce866d0f4a129424185150aca192432285f30b02143c3a584d5106e2dd415086dd0f421b3c28381c9039a0bf226ac3f5169e1e52127c7db0fae0ab426182c50906093c3228581106e0fb42e384a50cc22d9c26a828701f20f9226dc6250fb1130e2bd855d14c90f7607e8b40848313ec37f42178f0e1d4c3b487d509b61c7a0b2c0930add02a638f82c70ed1006e3be801a80d713b43148bb080370594054806b0036085c2be8adf178e09021edc2af19061952035c0a90aea085c00d806b04810e7634f87d686b30f743eb4355894a2eaa1a7c2b906250aa615082a906261b8a15bc8d90dbe2952129cb1d036318fc41b40a98efa02a40b2c01b19920ada054c1b102ca0f6c5a78be701520e9c2b041b18af614b412981b1062105961a7816519910d3e0b2801b056f15ec2a3416582ca0d5415b83a718590ade0b28355073a0adc15e83a704aa30bc1ac834e873b05941aa8b6b17f90d560b2839d0caa29641ce84fd00360d54160439d820a0e721aac29118e20d521cec39d074e03fc5a78c6107c611bc23e85d11032332c5fe439d82ca0afc12a8c2f04a60d3e297834e84a71a7459e41658af6094c1ce83a717fa05942368476873b15ec15bc2b717f9094e07c839d0af621740d08310815302a4035424f8c82093c28a877683fb0f8c23c8b4081ef182c619401b80362f72035cb4f178e01ac02bc05707d5006e00d85390a6e2fd462380f681fb139c59e85ba8037006c09f83fa8057023c01540d383fa07fc500401b8efa006c1fd80d312ea290453282630ed103de11287d680372d0c01b80f7003603f40808477158503f62bd8b430082010c07b867901fa0adc40d401b9686085c2bd8bf5006e006c2cb855701fe040c59e8b4f16820f8c596825308fa1a3c2614597862215ea00dcb43008203dc0218679042e) (ReplayFast.packedGroup 6 0x287450181ff122d01be56f806e834306841df41db9036068e5fe83be833f1f6461487528333067c0d2819913e5015e02b81a2838b07ac52741b3887a1fc20d8c1c7036207b203ac075003215f440d8b2881d703ac21882e883632e5c232821081cb038c07241778f061f042a8876482bb1c5c49b402b945a2554509802b12310296052830a82432174090402b8056281a03ac15d003201d4280817710360efc5fe84290296217438a881c830b0d2c54a8b270c22051c0914177803205be40d83a7077d054e3b0855a80eb006403a8b270282050c0a98501077e311c1c3862282bb006440d812280eb01d416f814102a62f8400c8501078a1aa418b815b8826188a0a9c01902472ca42bf40758ae211d403a81230aae0f8a091c57108d61c4203acca30ae211cc03a4121839612742d385d108fd033640d80ef079e054a04dc04104f101d60778c3480c700dc4494047867630b200cc01b0246026c02387cd062204842b980470032006c18882a101361ee43e5839302461d4409287d1019a2c4439780f90f0a0af455681d50e3a2af43e48513162e1924322864b0bce17cc2e3859f0b0601d4031815d081503363e887b90f960e4c1fc85010f5a0e641f88485112a10a41d78a7d05ea0bbc40d89d114e625942ee832501be2a641e88af7019a17ba091c51f01361f2c023801907f20c44090857d169e0044664839903c20e02090c3f90a023324082832e822b04543fe8395101504561c988008137026c00d816f008e00641fc83e303622d3c36384390ec22a0453a83f11665026e08a81210eba05bc00d80470032026c3a4851509f20fe4189875706220e4c58582bd0c96160c091874d07320fc40bb8a9c824714543ab8b0b0c8a167c0ea86490726197c588806301f217ac556815b02ba1bec0ed8abd0ea9045602381150a020fe464f857d0675048608a8185169e06ca03ac4b104661304145845f08ce071466884c906f6069c10f807480c72c4407c83f915861cac1b7806302460ffc09041b382de011c462864b0b06006400d831105421d840fe840b080a04441f88781046606cc165876283fb006c00c804707f20e643b0851506220af442e82a10a0205bc1e38177075e0fc417787810466130438c84370f6230ac37e4185808e045400c801b07f20c4415e885d0a0205bc5a7818483b70c1c25385e70c1617cc1bc837d08560e5c22e8443084a13220c2c7f507261edc1cc83f102ee10a453e4177878e0ebc177881b14e60edc4b2411582de006c02380190137041439783f904fe2c141f38ca70ec20e641a0809b09622314324864b0bce160c1bc8115080a102c08881da822b0edc40d896511620454498409b8f6e1bbc1f8809a82df006c00c81770f820f2c0b7804707f22d3c54a87ab0d8e1efc3b083f1002229f20bbc16f008e15cc5b7416f8032006c3a7804707f21f143df8ae90c8a171c18882a102de0fc43d58b110d9203e43c18233030905be00c87c500361d3c28a804702de1e0c2eb823307f2140418987bf15d219142e382bd03aa05dc58880f9030b162c14341778f7e2ba432585830c9217cc25286730ce21eac3b08cd307921b420b7c3f90cea041439782310d4a126c3d5876107321b8404dc0650915011e04d80470ea103ce2f98176808f026c3ad816f013606143aa8307013603cc00c801b09b20afc3a482ad148e0cd418e831b0872293c021804705e605a40f5ca4b0806271a0c2c01b02de0fcc04d80f309b2228c5f782bf0e921d1437d82c5055a070c2e484b508b629442e583f706121d320b7c0190e9e026e0b78019030a03cc26c82bf01361fcc00d83931496073e5a7839882df03cc0c281cf057e05bc15884f5114622043c687230b722d3c3d9416f839e0afc0c280190036166c31d85f305620fcc2538393089e133c0b7821b08760ac40f588830e5630d20e7c4d901e5061600c87c3056200640798b4f09b20afc3df82590732292a079c0f30ea203cc3ad8b4f0032006c07983f30eba1d3c3a688c5091e1924322864b0bc216042c18ab11746046455741778876113a0bac21d099d03ce0798019003605d40bb87b90f9e1f341f983f5049d05de07981750032006c0bb87c30fee231427883cb0c8e176c277876e82ef0fcc27a8b890c7218cc2ed8a99118a1f041e584ef0ec903ce00c801b01e605dc0c283f107e609b20c2c09b057e0b540e781fd0c9219142f3860b0b022e243e187ed09fa17a430f8397030a1ed20fecb17118a1ef20e7c2d501361f143fd87ef171218ec2f3860b0c3e10ac1cb84fd0f6e061621d818507ee188419a842c82ef03cc04d82290032006c0fe81cf07e20fcc3da87c30ff61e445b88abd118a1f940bb86ec83fb1f443e7878509ea07f20e7c019045212ec07981cf05361f0c462864904da0aa43f9429b8a2a2e243198a99118a159c2c58782839f006411484bb01e6026c3e287fb0f262e24119863b0c662acc14d80f9051607043778abd039d0a6e00c87c509762c440e7c7b705521fd2079c22905b6073c3fc829b0af60d640798c348453006400d84ad04520b5417882a701360d845c48633061e2a6436287c5060e1fba16ac7d10f9e1f243848b88854f006400d84ad020a0bc415382d5171218ec319860b15321b143e287710e522f343f742a786fe0ce4322858117121f0c153872686ff)) (q (ReplayFast.packedGroup 6 0x1c640d9801907720e540e0863b01fe1b320d9c66f19720ee20bfc2ad0c9a0ee20bac4830e0e1dac17b801907e60ee40ba863b0dae03fe2f989f5171d028e0d9825c803b09cc13a816505c20b1413787910ebe1c3400e86d901461e2407f817f0f020e540ba417f968a2dc421d85ab0f1503fe13783f30f21028e10e81bf04de1d7c3c884bd09e60e3c3c583f309250076137816505c203fc3c0849f01460d14137870d09521e44241875f0f1600743c482ed09e630cc3038ae30bfa160430d84ab197e131417a83ed071a0b3200ec4bd093e0d140bf81c9039a09bc334801909f6141c17d80b9003903fe137827502ca0b8438684a90f22120c3af83ef072a03fc3c58217098a10ec1768b8f0031085e30d861915c6160461985c514321e2421d821681ff0e541f7870d0952120c25e8af90f122dd431d85f3098a10ec2138611020603fc20d818084d7146c0c3826a84eb09bc3c342738afe18b20bac2b302e909be16f816484db189c1b2838284cf02d459440e981d2201a130c6bd05921e3202cc059035109761138a2a83770f5c0dd425b92ae049c4e34101816a04aa009cb6f0afa0fe41f2850100260404659425987ae004212bc6150a9d004e1fc8013199109565a38a2a801f00dc01e83a1001d093e12a8170849b049405a424789a223da122c403147508ce0df821d0889020e2548441010632da100c4af030e080206cc967146a099450740d78e56035a05ec0bd01b108c625a854908d108a609f8c82841715cc5b5405b80b6082c043411f98ae0c0426b4091823e047445e400581220ddc002421f8a12317a0bac4a902e9082e02e817e840b087438641ff80b231120dec1bd02fd07f605d8a9b16ae0f620ddc5090a7e09340b840e781ce0daa023cb61069a06ec0234057881e070c13e4015802a015a051c015014507be00a825683db005429541e5802a1baa0eec0150489076e00a8b06836f005464b41b5802a0dca0d5c01508ed015600a80548347005410241a1802a30d20cec015179d063e00a8b9e817b005405e4189802a0e220c0c015168102e600a80b882ff005423f4171802a13a2068c01509fa0d340688b28821b1f040b8871a8203005418c401789be005a07ec6a705661b02074c2490f2d037e5df8b5481ab031c54b8942819b00540788b5f0a61032e00a8477159d02c6156878c81172b1463282be80c71b0415886aa808f011c1a64049846e16da01dc4fd0d21005e28c83ba802b212400b8015019600cc017841108262c4c06a883f0d361a5434b843f114d005e00b8c050076005c00a847308f2139c45480e910ba214c04580cd04be05bc57882270afa02c410585708077174c074401781d2217401d8049002a139c2088417182a058c0c08b8104be005a024c03b074e03a42ab8589002a018c60a8280807703a4454855710ba022c60680df111e0bd42368417007605fc0248041184d022e1d380df002a227c40b886101fa22140458119105d03f600a80df074e227c40b887b01d100ee23d846d03de00ea074c0150afe22a206fc0151141033642e81b6811700544268847102d018e00a84110826113443a85210fe100ee441888f0822229c41681dd10d5008e00c8162802b005423c83a707c5005600a84e302c6018c07e4015911e0bd4239847b09ce11b42098417082a138c066810d016e2e4c011853f0e1e022c294833d0b3200ec020804517b206d437a81ed003a2b0c00a825f077e02d40808bb68117227c1c38a4d077a006c073883f01d1008e0868b93019a147c209841709c6096c617818f180220cc011808b033a037c01780fd0169037e4478329077e062406f8af1107d022e0118413021a2afc13a841117e5008e0868b930826105c6008833111e0334617818f0652096c396851f0046104444f808b034206741ea80e3109e215440f81dd10c106862368535067e1954441410d821a0336239847917362e4c60d8c19007a00cc589883f0716149c34980cd113d03a60748808831f063c42d40df911e008c5d480e301bd043642f884b021a20b2074c0e91071037e06f883a831f20a408c887e82b700f401b83a0826b262c194898c819700f401d84528053167406540218046008412e86d3080627f2012c029004a06ac4858403121902ce13082630165044635586bf04de1ab2072c433056d03864db82651341033e506827312b503361b4839a811b0394070867f137501d605b85f680df02b45f2404796522d8459d83370b0d006600c8075002e011c5948b61019e307a02bc3ab0119011e13d8017808e01d402b8c15024a206c07780cd0a02030c103814302b6005c0c78408808f006402381db10360532023c047028e068c00c404780ea0064023805700de05bc1a840cd83c20332023c057093a01d402382b90269011e00c807500ae05bc02340b384ce281202bc01900ae01d41a6405780ea015c2da82fe80af015c0f080b30032015c03a80cd115205040d040b380ae078437b844b03ca072c02b829d09ca139c311405780ea015c059856d0b6a223412340b380ae02cc08282be8167015c082844b0ded015e0fe82bf00ae067c03a8b110e060e641fd871280af01d400c83b1024a27044c2810d0222234c51f805710360e9c51c89530e2602cc51e41fd803207f42258b1307b907f603a8a588363302c0d841eb8996) (ReplayFast.packedGroup 6 0x1ad41ca842104961aea0a5c0630b261ae20a2c2a1017b03e405e86ac82672db435d412d969e1ac2090c6bf09da0fa435e411f88d6084a08dc88b0185043631582250fe1030e06183a70ba20f8a061c0c3008a048455281e90af614940b68180818701140f481210b4e2a9406181ab1592168c22685771521030e2d38aa503d2030c2d181ab1591030e5528740808b169c2b58121008a15fa048c4dd012206a2022c1e9154a060411f82371796011406140ff859608d428b811e81db25d40768a8a81ef089c12a40e18a12331c2ac40df9416286c0fd891c819f0d0c11840bd85960a62031c01900c5003e007801a81670514246409386ae060a040c9b5127209944cf4055869a2ffa013c0b3019d00161918004803f1adc05a8163003e04b40c488da803f058c05a80550a3e1adc4ac80bd074e273400f815702aa0464521812d14c230bc5188081004e06940cd8a1b141608246264081865a0c9452e808114b5009e013809304e102f605e811b14c502f60b189cc80ab015435b4093818e0f4a02ac0b502562f9405081328027003c05e80131946003c05e86b700aa06ac0b1827b033e024c14a80b503ba0efa02ac00f00a9024e05a809280ab163c02a40bd801e099a02ac7d700aa1c7c580878680ab0154241871f001e1adc57f82c501be142405e40df855a0a0c643817107da08bc2a98b1b16f902f6156800f0d6e03ec3b48753046a1a0202ac71f001e1f6c05e8b4c801f1f5c451871f0032003c0d58786801f037c00782a10621003e00c82770b96063c2d788a30ed20b1c007857304162db41aa86e2801f1da4163823904761f6457987d5096e003c64a86e3039a127415d817d00aa07c206fc7db038600641568509088e05c403980f9045e0f8c14583ed04a5017602e83ea802f0a8c0638307002d01260e88048811f15ec047404f81be013c3c840df9146032628080c8817b15cc009404f809e1e142a58b4d0afe02f40928266817b228c357404f8f0e013c3c784fd0f1a0e541d8835311461d7c35780bd018e259c211831515e9013e2a58787170e0fbc06c863d0f06160c02784070d5d036627683cb15a903361cc857f150d03261fc800a805b00b44de405f8ae608b2005cc6107ca0f8c0b8805f001502a65b084fd019a0d32005c00b0151012e005804a8117002c04540c5801607da024c00b009101ce005859080e3002c14f405780162fda01ec00b06b500e60058c64806f002c610403380162b12018c0310c1e0382018c15d127500be3808a24805b091451a400d91461364006804f0f861e0c38d8765090605fc3dd400d801a2fbc16282df05c201ec25b80190f061c6c3b2823503862a8414685cb001e1074370400f890e08ca006c4d9001a01ec3c1400d801a01ec3b2400d801600342b980191146003c15d8191005e00b4018843b089a037c65d864301f23192018c5730a92128c5c787e30c12120402b8341152900be10687ff019100b622082350946070c0c382c7196e32f457986f10c1a03e408980c50b0a080c038814b182a2f8422a888b118d003e03d810d0dc1003603d87bc8017002c58986768017002c0168033001a0e1433a400b801a00cc0168b5b0cf62c4c006800b007200cc018802f007a038c1c9800f14ea0f7c29b8533060e036421a8666801f0034019802d005e0e4c07b82468017002c2e7800d969e056a005c037007a0e7c01c812502c200cc017800b078605940ac86930d12002c0928039006e00cc016802f0be2091c1db892109d6057c4ee400b969e002c01c803d16260f7a005c00b02b6173a005c125005e00b424a812916260034005810b001e2d4412c80ff0d461a6432e80730d19003e09283a7001d0596019802f13ba250c4f2840d0d0d038e00d86b681b7036c071896c824f2a2c27b8a7a81ff0b7407f407380e600cc01685d481ff086432981da81ef13fc53a40bf816a0daa03bc44f00ee1512054c0bf05b2042a049c9bd12a2049c4c1408f844e2144515407b9936013a029c3a3077d013e00e826f0f1a1db43f9823500a61c8c163804f0fc213cc24480b104ad013e0278b6d003a014c39187f30eda09bc3c684bd00f613b43f88af916e21f5c2e0817e80f71e343b68723058e08d43f9857f15f22dc42e086e90556095a027c01d0eda1fa402980a904de1e3439187f302ca0dd43b6804f060a2bf40a48610809f146c25782c7038608d4135842f0c0e18342e385810b0a16fc309828504062b84134808f034a08842ca804e80a72f7c1708092809714246208170803b18b40c28053003203dc3f2801d04e6228c393876f097a004402587b503be1bb457c8b8f0c221fb421d80f91975012e3b787cf0a3a006427d88a30e4e070c33e84bd0ae20b141a2807b03a6012c12085410fda10ec65d820101f22d1c1f3826d0a0d03de029801904e6228c393876f0cfa12f400e8611030203e408182391882184c2d685cb01ee1fb2029c4bd0ae20b14451801d090605d407f84f300a61c1c1f986010aa9014e2798483114609bc11a80530cde18045b241758c5a061400d40ff890612f41398571058a228c00e826f01fe0d140ba823500a61c840d98497037905d625e84830ae20b1445187070ed60ab41dc86331566140c1178bf081ff03fc38384a902e903fe241823501fe118c25481b281ff08d424180530e42))) (q (q (ReplayFast.packedGroup 6 0x285c022817303ba00ba03dc24d00bb136400540178ada0b7c3168b6d0016017403d87bb0faa1da400b87c680f707d42b6805d05be002c316809a80bb01742b682df01a101760b0807b0c5a01740fa800b013700cc008856d0136058c1b580d70e25026e54b8327019101ee0d5827b033e290202ec5b502c6034c009405396a60172024c2b50091011e032873680672d3c03d87d70136002c019813900a61fc427683f30a9a18f42c186331532011c3b685fb080e205204dc03302721f5c02987f1008e04dc05884ed07e60d8c04d40b180f6002a04dc3f3080e0454592407b808e006c02387cb01d218e42ed809b006604e402987f109da011c3b6884300f6056c06f83ef01b2033c05887a901ce1842058c0330bda1fc203dc09b00f6228c05840e9813600cc09c80530fe213b45c3854f055a1e02073c3cb08e2098c07640df80661fc4074876c819f00cc3f8876d102609243cd40b1806604e402987f10eda033c09880b102fe1e02067c13900a6011c3b6879f02fe1cf2058c0330272014c3f8876d026203640bf879a813700cc3f8804702721c0c3e587b301b21efa029cb4f07b604e2019c053016206040198295164e026c029804716022fbc0c340b1825a026c092804702c602c407c80e68163026c023876d0fea1f2c2d087d68137002c029804703561f2c08286110e5e136409c87f50f661f5c3df81af0ead014e3c680470f96014c00581390eda014c07987d701be059a029c053008e006c04d878d02720fcc3b680ff0fe9026e029807b11462d3c3c683990eda04e43df81530f661c8c44b848f019d014e0588138808f1db409c804700a613640d58b010026058c60e872300161d5c16982b1139a271c0c7828f198601ae0c0815c80a7011c09c81330fe205742888ac119522db404d83ed003201341df805301620f1c283874100d504ce023878d02662ca40b7809a826704e40238b4f0f66123c3eb88a302fe1c8a04dc56d1582051c6614047827204b43fa80470f1a180c2ff87f10eae06ec0588a58808f1f5c3fa812d008e1fc404d8ca50265026e09c84ed0a2e0fb41fb87b3091e21145ca87bf05ae1c0c005404787ae14940d5809b008d05be133815c82671f5c09c8163183a04ca098c1390e72036439840c982c6107a05dc9c7123604c4521407397de2aa459385710ada01cc594818116760f5c27e80bb15960ebc0b784910ffe00ec19b80c882d705ac167416185be05820d2c0f5002b0f5c00a419d825a2a1a0cdc3f3055a03fa090c157035604820c8c13f007206020c7c291052606040b0413782ba18b201ac035026d045e0f98117023a25f20c3c7cb0eda1c8c3f480170f7d028e0ae80a281ab056406a40838882120c65b8083030e182c282862f07fa0d2200bc187095e005a099c3f313d5024e1148b72802b305c1d383a9014e02bc11180150752305c05380af074e0db409680110f6500561d38c17014e02bc1d4836d075602b400a81d901260d5c0f28a5903ae1b6c1568132809308dc024403d807a006a0c2c157005207120c1c25b130d0386128818080e701cc070417d80e61bda0bdc073055d023e039808e803b01cc00e417980e61002045c0730115048e039812282eb01cc225417380e619520b6c0730cdd0596039832082c301cc651415f80e618d20aec0730afd056e039857482af01cc160415580e61dba0a6c0730e4d052e039880c828b01cc3c8413980e61fca099c0730de504be03982be8217067402cc059021504b6039857a810f083c0d44005876e001202ec05d010d04060928100805301cc17c400980e61f6a002c005001200a2090c07305850136039804c820701cc3c282ad0f9d03de039857b01ed03f610286d880ef053403b40c9953e11440bd8c4880e7032400c8073152903ce130876c81c3328c2bc40df8b9a031c07d81590271034e5ae800a819b0064005404d85f2013205ec12f13dd012e1de830d0c22040c025404f809e1c32054c23902e605e412f81ad043d01de095800a80bf017c06f40658a12093a017c02f135d018e39485690e45017e069890f03f22452026c2c114b1002e032804d00ee002c27e818100c615cc02f80e105260cba031c06500161af412c86b7009a060427e8077154e1acc360806309220fcc41b854101e618ea005c065009a32a432c800a80ef0f94026c04d0d79018e03181ab0655013603b83f90d820fdc358848f0d6e0fb403284bd0c2203e4054857103020b1414a822f0d5e0cac02640a98d6e0e5436086bf0afe108409940778d6e0fdc358839507f2033435983f70d620fb435b83f90d8202f42a284a7072a123c032826703021ad411780a9087601dc32740bd872a123c2f185e70bbe16042fc8ab1191620da054c305060e109c35d40778876179403b86bb076a0ecc22483c10d71019603286bd0d861adc2bd86c107e603f425086b501521afa032c1450d620fe409086b30d7a332405e8b0900ca1a9a05ec2a10d7a04b435780bd0d85051609686af0d7a1b0c5888145066104b61fc8501069e1a9c09086b30d7a04b4032c35300ca0e4465386b707320fc44704121869604841f140fd81fa1b02090c1210d7a1b0c1f683f90af61b040aa86b501fb0fa430284f30656052c07e415587ae092c30881fd077d048635e86b70d861afc64d86c1154e0fb41fb81210d62) (ReplayFast.packedGroup 6 0x4c000801f001a0174007803f06ae05cc0be400d8002008c00d80210019008e035857c804314f462a80aa803f000400f8013001a0004010401b80260034000801b0043041402e401b80420d5c00d40218002007e0ae86508037000402b4013801a000400580130036039405b80b50afa005c23080908037002c0068015016a107c05e80b716910056000815c8027003400580010312004c0ae81e706be107a009c00d0312002c000801314b201bc01f8c6b016a013c6278617068e01a402180411606047422b809e80270034000857d002e01d2006c02b000200340ae8350801b0004006815d022e2962006c0190002003415a815d00ba0d5c328400d824a00bc0a74001800200340244011870a01da006c001001a0a4400b8c2f025a01540088b730032078402d401182420002006c00100ca014a004c3f70731000e1b383988003000400180f109fa032a001c00101c2014a000c009000204b400189ee8013000402c8119021e00240968003132e0d3400d8b4f00f602ac4764009800204b402a80590006147c004800d01a605cc0bd81d516e6138412182eb0ed207d44e0894701ba05ac1678a2b041e1a842d9400d8016057c0ac811d02e605ec3ee87690b260bf443e400980160b44173889b003d0006001801700a6142412c85410002002c05a8011001200343af87690e0e055424180348023002c0af831502b20ab400987690f8e031c4ab40098016005c029850900121d7c0aa80fb055a042c4bc400983ea002c00b80110052002c01583bf008a040c15680d5001100464da80811272098c04389c2801b0b8c0ca80308003005c0298509007a09642a0843b0006007400780010436304c0dc8011114600340c281c507022b6c1c9802307da116416287ff0c3207b42e38581045e008400a816c8043044c08788b8802b059431b83028023005c029850904b2150400081b9114608aa000c00f003a005c0298509007a09642a080030002004405281848023007402880668003228c00a800f003a049400b80530a12000c00683930042048c0088541032a000419e8be3008d000604682a50001008600180150046228c007801d002e014c28480b90486147c5ff85bd00760f5c59d8195008e07bc19b8be3054a07141c0802d007200940b683ad0d0a00840878135012d008e0a8807317fd005600b8029001e00740018259039e0712001c0ef09fa081c0b18be1182a008c0b480370106005400b803d04b21504013806300522d3c001406381de2f8460a8037040e169c2b84027824a011c017401581060054077816901422f8460a803702c604940118207025a0154013802f00c6024c08f82e4804f009c10881eb0e0d005600a808381c2008a00ac02302c613f400a82590a82228c0ca401589fa04b400a853e80ff11343048a9080bb18c4009800f01c600ac02e800f02c6003c0158013152e057420f407b8a861c4a03bc79902961dcc0cd880e80df01d4072406d8cae044c0c6405b817a002a02bc15d01c9013e03a803f14ed00e60cb819913fd00ae1f580b502c600ac1a5847508de002c03b81290312021402d80390116013c5d6812c809f11f4237805303c6055a01cc18300ae2e64014402b817e002a001c0a7015a019c451815d0a6a005c029801d024a02bc05080ad0302065401c804f0276000c0154067802e011c02940618ba2018201fc06704f600fc0ae8a4080cf0574033809300de0ad408d8067856a019c0e58297190601b416d80c3031201ea033c2b503960a5c6418067020a01ee00585bd083d01b600b810505d501ae12c815c80c7030c5cc82e480bf025404c88c080a700640b1805280bb02dc2304059825a2962029c175025e0064029800b103602dc02c4053825e008c00c800b02ea206c0c1403d84b21492017c00b007a017402f8053044e04b40478a2b0d3e018c017821d0dae145c11b835d03021b9c04180a280c7089c07e8a2a80a7002c16d803d00a5017e02e800b00be0b6c0a2405f807a03da02ec03d0506014e096804c809f005c0148157142d00f6005804f002e00745a78259073200f40c88184809f005c0ae804c808b013c38681b70f0100fe01f819f02b204940b1815d13dd00fe00c8110805f135400b8033058a00bc0a6803f00c500be394801789b200bc3088071002e0b745a780330732198c022815d00ae01260458180808b058c05a86e5001500be0178295052201140358a58808b00bc02282dd169e005c019866307320b7c0b182950522002c024818102ba06ac0b889e302f60e943354049820e042404e806d009205ec0bc8742808b0a54035862c805f063c0298b730b1a00bc00b8571097e01140a682b10df5014e58080170d9a053415980170b1a00bc2b8804580661c7c09284bd16a61c6c05d83931642292a017c0cd18fe0a5a00bc02f03ea2ebc00b815d044e011464181a0808b005c0ae8045052a0602022c02f03ea2ebc00b815d044e2dcc0d0402f805e13640b1402f805e011414a828f00ad01160358016805f2c9c022802f002e07d40ae84d500e2014c005805f00ba0a4c0c0405f806608740fa839d14ce1b8202ec10100e62a5a022c05d03ea011402f8bef0325017e00b815d047a0602022c05f03ea04940958b2716a500be02e812502c601ec02e812503ea0c7c266807f16a60dc45938291052a)) (q (ReplayFast.packedGroup 4 0x160048003000e050c000814101ea04942be8a8712ea24b45458409044a00140758a7a800f0004005800d00ba00240078007042a05dc1c9819c801f00042be8a64801b002400c8125000200fc017807080170024082800b0012000c09e813f0276006409280010afa06945fa8357009a30545ea8b43036202a4044800703161de2005c00100ba0024001813d027615f40058b5b0786049c008400b8002000c07a80010012000c09e813b0afa30140928a2b021a03ac1e6400982c6000e0008003007e005c2be800d001200ac005829102e62962005c0090016000400180170afa02d405e400d8012000400180170afa034a004c001000600fc0928019005e1352001c00102ba000402e807b00061b1c1f540038002017400a80d3002a000402e80090292000c009871314ca003c00340038012003403e8079074e02cc00a800100ba00343898c4b0d8e1b2c1cc8003073e0d4c1b281a3067a28ac02f89ef152229c453d80db034e0a22004c01b001a000402e801500261c4c0298bff0096002200dc00d0002017400a80130e260eb462583e1024a014c0a8802f0a0e007c5ef801a803f0034000805d0e26014c0928151005e002417281b5156e106419980c5008d006e00d800705ca299200dcb6d00fd004e1d3800c801f0dc400e81fe801b) (ReplayFast.packedGroup 2 0x660004001800502c605745f08c15003a2f7c5b688ab17ae11541124005800a16240014005800630140018be100160034000857d009a002400c80070286050417281c7000a2f745ea8357018205f40f480a909a60184036849918a1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16400 : (runProg 6 (evenMask 217) (s16400,get4 s16400 0) p16400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h106 h109 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s16400 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5676 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1151,(R (R Z7575 u47 47) u111 111),Z1151,Z1151⟩,Z2469,Z3778⟩,⟨⟨Z329,(R (R Z6557 u47 47) u111 111),Z329,Z329⟩,⟨(R Z1446 u96 96),(R (R Z7837 u47 47) u111 111),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u53 Z2754 53),Z4480⟩,⟨⟨Z639,Z6934,Z639,Z639⟩,(R u106 Z1755 106),(R u121 (R u106 Z2978 106) 121),Z5199⟩,⟨⟨(R Z913 u66 66),(R Z7342 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,Z2010,Z3331,(R (R Z5509 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5974,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1208 u32 32),Z7663,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2607,Z3831⟩,⟨⟨(R u68 Z365 68),(R Z6686 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1500,(R Z2805 u120 120),Z4692⟩,⟨⟨(R u14 (R Z673 u10 10) 14),(R (R Z7019 u47 47) u111 111),(R u14 (R Z673 u10 10) 14),(R u14 (R Z673 u10 10) 14)⟩,(R u4 Z1822 4),Z3072,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u4 Z984 4),Z7414,(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R Z2082 u112 112) u120 120),Z3465,(R Z5566 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6234,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z7731 u47 47) u64 64) u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2671,Z3880⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z6792 u64 64),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2848 117),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z737,Z7197,Z737,Z737⟩,Z1871,(R Z3102 u123 123),(R (R Z5294 u112 112) u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z7443 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2239 u105 105) u123 123),Z3583,(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,Z6342,Z225,Z225⟩,⟨Z1346,(R (R Z7788 u47 47) u111 111),Z1346,Z1346⟩,(R u53 Z2728 53),Z4272⟩,⟨⟨(R u4 Z563 4),Z6870,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1599,(R u57 Z2929 57),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z7274,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z1948,Z3211,(R (R Z5424 u91 91) u112 112)⟩,⟨⟨Z1101,(R (R Z7476 u47 47) u111 111),Z1101,Z1101⟩,(R u109 Z2330 109),Z3675,(R (R (R Z5639 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5718 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1161,Z7593,Z1161,Z1161⟩,(R (R Z2478 u47 47) u64 64),Z3787⟩,⟨⟨Z334,(R (R Z6590 u47 47) u111 111),Z334,Z334⟩,⟨Z1471,(R (R Z7843 u47 47) u111 111),Z1471,Z1471⟩,(R u53 Z2758 53),(R Z4528 u112 112)⟩,⟨⟨(R u109 Z645 109),(R Z6945 u64 64),(R u109 Z645 109),(R u109 Z645 109)⟩,Z1787,(R u121 (R u106 Z2982 106) 121),(R Z5210 u91 91)⟩,⟨⟨Z938,(R (R Z7367 u47 47) u111 111),Z938,Z938⟩,(R Z2028 u111 111),Z3355,(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6010,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z7679 u47 47) u111 111),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2623,Z3859⟩,⟨⟨(R u68 Z372 68),(R (R (R Z6706 u47 47) u64 64) u111 111),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u14 Z1508 14),(R u53 Z2810 53),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z707,(R (R Z7031 u47 47) u111 111),Z707,Z707⟩,(R u4 Z1833 4),(R Z3077 u64 64),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),Z7424,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u106 (R u74 Z2177 74) 106),Z3531,(R Z5583 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6278,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1311 u10 10),Z7755,(R Z1311 u10 10),(R Z1311 u10 10)⟩,Z2694,Z3884⟩,⟨⟨Z514,Z6819,Z514,Z514⟩,Z1565,(R Z2883 u64 64),Z5048⟩,⟨⟨Z745,(R Z7226 u64 64),Z745,Z745⟩,(R u117 Z1909 117),(R u57 (R u53 Z3123 53) 57),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z7451,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2247,Z3593,(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6386,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1363,(R (R Z7805 u47 47) u111 111),Z1363,Z1363⟩,(R u53 Z2736 53),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u68 Z577 68),Z6879,(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1603 u96 96),(R (R (R u121 (R Z2945 u105 105) 121) u123 123) u125 125),(R (R (R Z5123 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z7281,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z1965,(R (R Z3235 u47 47) u64 64),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩,⟨⟨Z1123,Z7484,Z1123,Z1123⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3686,(R (R (R Z5643 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5732 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1176,(R (R (R Z7631 u47 47) u64 64) u111 111),Z1176,Z1176⟩,(R u121 (R u117 Z2538 117) 121),Z3803⟩,⟨⟨(R u4 Z341 4),Z6622,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1476,(R (R (R Z7852 u47 47) u64 64) u111 111),Z1476,Z1476⟩,(R u53 Z2762 53),Z4552⟩,⟨⟨(R u14 Z656 14),(R Z6970 u64 64),(R u14 Z656 14),(R u14 Z656 14)⟩,Z1805,(R u57 Z3003 57),Z5226⟩,⟨⟨(R Z968 u91 91),(R Z7387 u64 64),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2033,Z3385,(R (R Z5519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6042,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1239 57),(R (R Z7702 u47 47) u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2649,Z3866⟩,⟨⟨(R u68 Z379 68),Z6758,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u14 Z1519 14),(R u53 Z2820 53),(R (R Z4979 u32 32) u96 96)⟩,⟨⟨Z713,Z7182,Z713,Z713⟩,(R u68 Z1848 68),Z3093,(R Z5254 u120 120)⟩,⟨⟨(R u68 Z1008 68),Z7432,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2189,Z3543,(R (R Z5593 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6298,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u74 Z1317 74),(R (R Z7763 u47 47) u111 111),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R Z2715 u120 120),Z4080⟩,⟨⟨(R Z540 u91 91),(R Z6828 u64 64),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1569,(R u57 Z2916 57),Z5067⟩,⟨⟨(R Z756 u111 111),(R (R Z7245 u47 47) u111 111),(R Z756 u111 111),(R Z756 u111 111)⟩,(R u117 (R u109 Z1917 109) 117),(R Z3181 u64 64),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),(R Z7460 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2266 u42 42),Z3610,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,Z6470,Z281,Z281⟩,⟨(R Z1419 u32 32),(R (R (R Z7816 u47 47) u64 64) u111 111),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u117 Z2741 117),(R (R Z4425 u32 32) u96 96)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z6902,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,(R u65 Z1698 65),(R u57 Z2950 57),(R Z5134 u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z7289 u64 64),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1975,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z5442 u32 32) u91 91) u96 96)⟩,⟨⟨Z1127,(R Z7488 u64 64),Z1127,Z1127⟩,(R u14 Z2363 14),Z3729,(R (R (R Z5647 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5839 u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R Z7651 u64 64),Z1181,Z1181⟩,Z2560,Z3827⟩,⟨⟨(R u4 Z351 4),(R (R Z6662 u47 47) u111 111),(R u4 Z351 4),(R u4 Z351 4)⟩,(R Z1496 u125 125),(R u117 Z2786 117),(R Z4608 u120 120)⟩,⟨⟨(R u14 Z666 14),Z6995,(R u14 Z666 14),(R u14 Z666 14)⟩,Z1815,(R u57 Z3013 57),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),(R Z7397 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z2077 u112 112) u120 120),Z3422,Z5533⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z6090 u47 47) u111 111),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1270 121),(R Z7722 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2665 u123 123),Z3876⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z6787,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1535,(R u117 Z2844 117),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R Z728 u47 47),Z7192,(R Z728 u47 47),(R Z728 u47 47)⟩,(R u68 Z1857 68),Z3098,(R Z5264 u120 120)⟩,⟨⟨(R u68 Z1015 68),Z7438,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2212 u47 47),Z3568,(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6326,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u74 Z1326 74),(R (R (R Z7767 u47 47) u64 64) u111 111),(R u74 Z1326 74),(R u74 Z1326 74)⟩,(R u53 Z2721 53),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R Z545 u91 91),(R Z6847 u64 64),(R Z545 u91 91),(R Z545 u91 91)⟩,(R Z1578 u32 32),(R u57 Z2922 57),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u14 Z762 14),(R (R Z7262 u47 47) u111 111),(R u14 Z762 14),(R u14 Z762 14)⟩,Z1939,(R Z3205 u125 125),(R (R Z5349 u32 32) u96 96)⟩,⟨⟨Z1088,Z7468,Z1088,Z1088⟩,Z2278,Z3647,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z315,Z6502,Z315,Z315⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7827 u47 47) u111 111),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u117 Z2747 117),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨Z599,Z6920,Z599,Z599⟩,(R Z1738 u42 42),(R u121 Z2973 121),Z5194⟩,⟨⟨Z895,Z7297,Z895,Z895⟩,(R Z1998 u47 47),(R (R Z3313 u96 96) u112 112),(R Z5476 u91 91)⟩,⟨⟨Z1134,(R Z7530 u64 64),Z1134,Z1134⟩,(R u109 (R u106 Z2380 106) 109),Z3761,(R (R Z5651 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5687 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1155,(R Z7577 u64 64),Z1155,Z1155⟩,Z2472,Z3780⟩,⟨⟨Z330,(R (R Z6558 u47 47) u111 111),Z330,Z330⟩,⟨Z1447,(R Z7839 u64 64),Z1447,Z1447⟩,(R u53 Z2755 53),(R Z4488 u112 112)⟩,⟨⟨(R u109 Z640 109),Z6940,(R u109 Z640 109),(R u109 Z640 109)⟩,(R Z1761 u66 66),(R u121 Z2979 121),Z5202⟩,⟨⟨(R Z914 u66 66),(R (R Z7350 u47 47) u111 111),(R Z914 u66 66),(R Z914 u66 66)⟩,(R Z2024 u111 111),Z3337,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5982,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1209,Z7674,Z1209,Z1209⟩,Z2608,Z3833⟩,⟨⟨(R u68 Z366 68),(R (R Z6690 u47 47) u111 111),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1505,(R u53 Z2807 53),(R Z4696 u120 120)⟩,⟨⟨(R u14 (R Z677 u10 10) 14),Z7023,(R u14 (R Z677 u10 10) 14),(R u14 (R Z677 u10 10) 14)⟩,(R u4 Z1825 4),(R Z3073 u64 64),(R (R (R Z5243 u32 32) u96 96) u120 120)⟩,⟨⟨(R u4 Z986 4),Z7417,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u106 Z2173 106),Z3501,(R (R Z5568 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6246,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,(R (R Z7738 u47 47) u111 111),Z1288,Z1288⟩,Z2672,Z3881⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z6798,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,(R (R Z1552 u78 78) u96 96),Z2878,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z739,(R (R Z7199 u47 47) u111 111),Z739,Z739⟩,(R u53 Z1874 53),(R Z3103 u123 123),(R Z5297 u112 112)⟩,⟨⟨(R u53 Z1038 53),Z7444,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2240 u111 111) u123 123),Z3585,(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,Z6350,Z228,Z228⟩,⟨Z1347,(R (R Z7791 u47 47) u111 111),Z1347,Z1347⟩,(R u53 Z2729 53),(R Z4328 u91 91)⟩,⟨⟨(R u4 Z564 4),(R (R Z6871 u47 47) u111 111),(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1600 u91 91) u96 96),(R u121 Z2932 121),(R (R (R Z5120 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z7275 u47 47) u111 111),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,Z1950,(R (R Z3232 u47 47) u64 64),(R (R (R Z5431 u32 32) u91 91) u96 96)⟩,⟨⟨Z1114,(R Z7478 u64 64),Z1114,Z1114⟩,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z3682,(R (R Z5640 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5721 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,(R (R Z7602 u47 47) u111 111),Z1163,Z1163⟩,(R (R Z2479 u47 47) u64 64),Z3789⟩,⟨⟨(R u4 Z335 4),Z6606,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1472,(R (R (R Z7847 u47 47) u64 64) u111 111),Z1472,Z1472⟩,(R u53 Z2759 53),Z4532⟩,⟨⟨(R Z646 u78 78),Z6965,(R Z646 u78 78),(R Z646 u78 78)⟩,Z1788,(R u57 Z3000 57),(R (R Z5215 u91 91) u112 112)⟩,⟨⟨(R Z964 u91 91),Z7371,(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z2029 u111 111),Z3357,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6014,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z7686 u47 47) u64 64) u111 111),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2634,Z3860⟩,⟨⟨(R u68 Z373 68),(R Z6710 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1509,(R u53 Z2817 53),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z708,(R Z7033 u64 64),Z708,Z708⟩,(R u4 Z1834 4),Z3089,Z5247⟩,⟨⟨(R u68 Z1002 68),Z7428,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u106 (R u74 Z2178 74) 106),Z3536,(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z6282 u47 47) u111 111),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R Z1313 u10 10),(R (R Z7756 u47 47) u111 111),(R Z1313 u10 10),(R Z1313 u10 10)⟩,Z2706,Z3885⟩,⟨⟨Z515,Z6821,Z515,Z515⟩,Z1566,(R Z2884 u64 64),Z5059⟩,⟨⟨(R Z753 u111 111),(R (R Z7235 u47 47) u111 111),(R Z753 u111 111),(R Z753 u111 111)⟩,(R u117 (R u109 Z1911 109) 117),Z3158,(R Z5333 u112 112)⟩,⟨⟨(R u117 Z1058 117),(R Z7452 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2248,Z3594,(R (R (R Z5621 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z6390 u47 47) u111 111),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1367,(R Z7807 u64 64),Z1367,Z1367⟩,(R u117 Z2737 117),Z4380⟩,⟨⟨(R u68 Z580 68),(R Z6880 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R Z1604 u91 91) u96 96),Z2946,(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z7282 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1971,(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z5437 u32 32) u91 91) u96 96)⟩,⟨⟨Z1124,(R Z7485 u64 64),Z1124,Z1124⟩,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z3719,(R (R Z5644 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5749 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1178,Z7646,Z1178,Z1178⟩,(R u121 (R u117 Z2544 117) 121),Z3806⟩,⟨⟨(R u4 Z345 4),(R (R Z6642 u47 47) u111 111),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1479,(R u53 Z2763 53),(R Z4596 u112 112)⟩,⟨⟨(R u14 Z660 14),Z6976,(R u14 Z660 14),(R u14 Z660 14)⟩,Z1808,(R u57 Z3010 57),(R Z5228 u112 112)⟩,⟨⟨(R Z969 u91 91),Z7393,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2038,Z3386,(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6050,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1242 57),(R Z7704 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2660 u123 123),Z3873⟩,⟨⟨(R u1 Z398 1),Z6773,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u14 Z1520 14),(R u53 Z2821 53),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z716,(R (R Z7185 u47 47) u111 111),Z716,Z716⟩,(R u68 Z1851 68),Z3095,(R Z5261 u112 112)⟩,⟨⟨(R u68 Z1010 68),(R Z7433 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2191,Z3547,(R (R (R Z5594 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6302,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1319,Z7764,Z1319,Z1319⟩,Z2716,Z4120⟩,⟨⟨Z541,(R Z6838 u64 64),Z541,Z541⟩,Z1570,(R u57 Z2917 57),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R Z757 u111 111),(R Z7247 u64 64),(R Z757 u111 111),(R Z757 u111 111)⟩,Z1924,(R Z3182 u64 64),(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨⟨Z1070,Z7461,Z1070,Z1070⟩,Z2267,Z3613,(R (R (R Z5632 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z301,Z6478,Z301,Z301⟩,⟨(R Z1420 u32 32),Z7819,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u117 Z2742 117),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z6904,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,(R Z1706 u105 105),(R u57 Z2951 57),Z5136⟩,⟨⟨Z859,(R (R Z7290 u47 47) u111 111),Z859,Z859⟩,Z1976,Z3291,(R Z5455 u91 91)⟩,⟨⟨Z1128,Z7490,Z1128,Z1128⟩,(R u14 Z2364 14),Z3756,(R (R (R Z5648 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5843 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R (R Z7657 u47 47) u111 111),Z1182,Z1182⟩,Z2576,Z3828⟩,⟨⟨(R u4 Z352 4),Z6666,(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1497 u125 125),(R u117 Z2787 117),Z4612⟩,⟨⟨(R u14 Z667 14),(R (R Z6998 u47 47) u111 111),(R u14 Z667 14),(R u14 Z667 14)⟩,Z1816,(R u57 Z3014 57),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),Z7403,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2078 u112 112),Z3425,(R Z5538 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6174,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1271 121),(R (R Z7724 u47 47) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2666,Z3877⟩,⟨⟨(R u65 Z424 65),Z6789,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1544,(R u117 Z2845 117),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z732,Z7193,Z732,Z732⟩,(R u68 Z1862 68),(R Z3099 u123 123),(R Z5278 u112 112)⟩,⟨⟨(R u68 Z1016 68),Z7439,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2215 u47 47),Z3575,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6330,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u74 Z1328 74),(R (R Z7779 u47 47) u111 111),(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R u53 Z2722 53),(R Z4228 u112 112)⟩,⟨⟨(R u4 Z551 4),(R (R Z6853 u47 47) u111 111),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1593,(R u57 Z2926 57),Z5103⟩,⟨⟨(R u14 Z771 14),(R Z7264 u64 64),(R u14 Z771 14),(R u14 Z771 14)⟩,Z1942,(R Z3206 u125 125),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z1090,Z7470,Z1090,Z1090⟩,(R u106 Z2282 106),Z3651,(R (R (R Z5636 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z316,(R Z6530 u64 64),Z316,Z316⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z7831 u47 47) u64 64) u111 111),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u117 Z2748 117),(R (R (R Z4456 u32 32) u96 96) u120 120)⟩,⟨⟨(R u14 Z602 14),(R (R Z6929 u47 47) u111 111),(R u14 Z602 14),(R u14 Z602 14)⟩,Z1744,(R u121 Z2974 121),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z901,(R (R Z7304 u47 47) u111 111),Z901,Z901⟩,(R Z2001 u47 47),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z5489 u91 91) u112 112)⟩,⟨⟨Z1135,Z7540,Z1135,Z1135⟩,(R u106 Z2391 106),Z3762,(R (R Z5652 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5689 u112 112) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1158,(R Z7587 u64 64),Z1158,Z1158⟩,(R (R Z2475 u47 47) u64 64),Z3784⟩,⟨⟨Z332,Z6562,Z332,Z332⟩,⟨Z1469,(R (R Z7840 u47 47) u111 111),Z1469,Z1469⟩,(R u53 Z2756 53),Z4512⟩,⟨⟨(R u109 Z641 109),Z6942,(R u109 Z641 109),(R u109 Z641 109)⟩,Z1765,(R u121 (R u106 Z2980 106) 121),(R Z5208 u91 91)⟩,⟨⟨Z917,(R Z7352 u64 64),Z917,Z917⟩,(R Z2025 u111 111),Z3339,(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5986,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1211,(R (R Z7675 u47 47) u111 111),Z1211,Z1211⟩,Z2610,Z3837⟩,⟨⟨(R u68 Z367 68),Z6694,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u14 Z1506 14),(R u53 Z2808 53),Z4732⟩,⟨⟨Z705,(R (R Z7024 u47 47) u111 111),Z705,Z705⟩,(R u4 Z1827 4),(R Z3074 u64 64),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),(R Z7422 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u106 Z2174 106),Z3503,(R Z5570 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6270,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1299,Z7750,Z1299,Z1299⟩,Z2677,Z3882⟩,⟨⟨Z493,(R Z6805 u64 64),Z493,Z493⟩,Z1553,(R Z2880 u64 64),Z5042⟩,⟨⟨Z742,Z7200,Z742,Z742⟩,(R u117 Z1900 117),(R u57 (R u53 Z3110 53) 57),(R (R (R Z5314 u32 32) u91 91) u96 96)⟩,⟨⟨(R u53 Z1043 53),Z7447,(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R (R (R Z2241 u105 105) u111 111) u123 123),Z3589,(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),Z6358,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1349,(R (R (R Z7795 u47 47) u64 64) u111 111),Z1349,Z1349⟩,(R u53 Z2732 53),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u4 Z566 4),(R Z6873 u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1601 u91 91) u96 96),(R u121 Z2934 121),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z7279,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,Z1961,(R Z3233 u64 64),(R (R (R Z5432 u32 32) u91 91) u96 96)⟩,⟨⟨Z1116,(R (R Z7480 u47 47) u111 111),Z1116,Z1116⟩,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z3683,(R (R Z5641 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5723,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,(R Z7604 u64 64),Z1165,Z1165⟩,(R u57 (R u53 Z2512 53) 57),Z3792⟩,⟨⟨(R u4 Z339 4),Z6614,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1473,(R (R Z7849 u47 47) u111 111),Z1473,Z1473⟩,(R u53 Z2760 53),(R Z4540 u120 120)⟩,⟨⟨(R u14 Z654 14),Z6966,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1802,(R u57 Z3001 57),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z966,Z7383,Z966,Z966⟩,Z2030,Z3359,(R (R (R Z5517 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z6018 u47 47) u111 111),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7691,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2635,Z3861⟩,⟨⟨(R u68 Z377 68),Z6716,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u14 Z1510 14),(R u53 Z2818 53),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨Z710,(R (R (R Z7035 u47 47) u64 64) u111 111),Z710,Z710⟩,(R u4 Z1836 4),Z3090,(R Z5251 u112 112)⟩,⟨⟨(R u68 Z1004 68),Z7430,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u106 (R u74 Z2180 74) 106),Z3539,(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6286,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1315,(R Z7758 u64 64),Z1315,Z1315⟩,(R Z2713 u120 120),Z3886⟩,⟨⟨Z518,Z6823,Z518,Z518⟩,Z1567,(R Z2885 u64 64),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R Z754 u111 111),Z7242,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u117 Z1913 117),(R Z3179 u64 64),(R (R Z5340 u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),(R (R Z7458 u47 47) u111 111),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2249,Z3595,(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6394,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1394,(R (R Z7812 u47 47) u111 111),Z1394,Z1394⟩,(R u117 Z2738 117),(R Z4396 u112 112)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u1 Z1663 1),(R u57 Z2947 57),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z7286 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1972,(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120)⟩,⟨⟨Z1125,(R (R Z7486 u47 47) u111 111),Z1125,Z1125⟩,Z2348,Z3721,(R (R Z5645 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5813 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1179,Z7648,Z1179,Z1179⟩,(R u121 (R u117 Z2550 117) 121),Z3823⟩,⟨⟨(R u4 Z346 4),Z6658,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1485,(R u117 Z2784 117),Z4600⟩,⟨⟨(R u14 Z661 14),(R (R Z6979 u47 47) u111 111),(R u14 Z661 14),(R u14 Z661 14)⟩,Z1813,(R u57 Z3011 57),Z5229⟩,⟨⟨Z970,(R Z7394 u64 64),Z970,Z970⟩,Z2044,Z3388,(R Z5525 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6054,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1248 57),(R (R Z7720 u47 47) u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2661 u123 123),Z3874⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z6778 u64 64),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1531,(R u53 Z2822 53),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z717,Z7189,Z717,Z717⟩,(R u68 Z1853 68),Z3096,Z5262⟩,⟨⟨(R u68 Z1012 68),Z7434,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2197,Z3550,(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6310,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u74 Z1320 74),(R Z7765 u64 64),(R u74 Z1320 74),(R u74 Z1320 74)⟩,(R Z2717 u120 120),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R Z543 u91 91),Z6842,(R Z543 u91 91),(R Z543 u91 91)⟩,Z1571,(R u57 Z2918 57),(R Z5081 u112 112)⟩,⟨⟨(R u14 Z759 14),Z7251,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1935,Z3183,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨Z1076,Z7462,Z1076,Z1076⟩,(R Z2268 u42 42),Z3620,(R (R (R Z5633 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z302,(R Z6490 u64 64),Z302,Z302⟩,⟨Z1435,(R (R Z7820 u47 47) u111 111),Z1435,Z1435⟩,(R u117 Z2744 117),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u68 Z589 68),Z6913,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1712,(R u57 Z2953 57),(R Z5141 u112 112)⟩,⟨⟨Z864,(R (R (R Z7291 u47 47) u64 64) u111 111),Z864,Z864⟩,Z1977,(R (R Z3311 u112 112) u120 120),(R (R Z5457 u91 91) u112 112)⟩,⟨⟨Z1129,Z7506,Z1129,Z1129⟩,(R u14 Z2368 14),Z3758,(R (R (R Z5649 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5966,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1186,(R Z7659 u64 64),Z1186,Z1186⟩,Z2581,Z3829⟩,⟨⟨(R u4 Z353 4),(R Z6670 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1498 u125 125),(R u117 Z2788 117),(R Z4656 u112 112)⟩,⟨⟨(R u14 Z668 14),(R (R Z7006 u47 47) u111 111),(R u14 Z668 14),(R u14 Z668 14)⟩,Z1817,(R u57 Z3015 57),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),Z7412,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2080 u112 112) u120 120),Z3427,(R Z5552 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6206,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1279 121),(R Z7726 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2667,Z3878⟩,⟨⟨(R u65 Z427 65),(R (R Z6790 u47 47) u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1547 u78 78) u96 96),(R u117 Z2846 117),(R (R (R Z4987 u32 32) u96 96) u120 120)⟩,⟨⟨Z733,Z7195,Z733,Z733⟩,(R u68 Z1863 68),(R Z3100 u123 123),(R Z5281 u120 120)⟩,⟨⟨Z1023,(R (R Z7441 u47 47) u111 111),Z1023,Z1023⟩,(R (R (R Z2236 u105 105) u111 111) u123 123),Z3577,(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6334,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u74 Z1331 74),(R (R Z7784 u47 47) u111 111),(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R u53 Z2724 53),(R Z4240 u120 120)⟩,⟨⟨(R u4 Z554 4),(R (R Z6860 u47 47) u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1594,(R u57 Z2927 57),(R Z5108 u112 112)⟩,⟨⟨(R u14 Z773 14),Z7266,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1945,(R Z3207 u125 125),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨Z1093,(R (R Z7471 u47 47) u111 111),Z1093,Z1093⟩,(R u106 Z2284 106),Z3671,(R (R (R Z5637 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z327,Z6546,Z327,Z327⟩,⟨(R (R Z1443 u91 91) u96 96),Z7833,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u117 Z2751 117),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z637,Z6930,Z637,Z637⟩,(R u106 Z1746 106),(R u121 (R u106 Z2975 106) 121),Z5196⟩,⟨⟨Z908,(R Z7306 u64 64),Z908,Z908⟩,(R Z2002 u47 47),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z5490 u91 91) u112 112) u120 120)⟩,⟨⟨Z1137,Z7541,Z1137,Z1137⟩,Z2465,Z3763,Z5654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5704 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1160,Z7591,Z1160,Z1160⟩,(R (R Z2477 u47 47) u64 64),Z3786⟩,⟨⟨Z333,(R (R Z6589 u47 47) u111 111),Z333,Z333⟩,⟨Z1470,(R (R (R Z7841 u47 47) u64 64) u111 111),Z1470,Z1470⟩,(R u53 Z2757 53),Z4520⟩,⟨⟨(R u109 Z644 109),(R (R Z6943 u47 47) u111 111),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1782,(R u121 Z2981 121),(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨⟨Z935,(R (R Z7359 u47 47) u111 111),Z935,Z935⟩,(R Z2027 u111 111),Z3341,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6006,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z7677 u64 64),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2611,Z3854⟩,⟨⟨(R u68 Z371 68),(R (R Z6702 u47 47) u111 111),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1507,(R u53 Z2809 53),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z706,(R (R Z7028 u47 47) u111 111),Z706,Z706⟩,(R u4 Z1831 4),(R Z3075 u64 64),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),Z7423,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u106 (R u74 Z2175 74) 106),Z3527,(R Z5571 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6274,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1310,(R (R Z7751 u47 47) u111 111),Z1310,Z1310⟩,Z2679,Z3883⟩,⟨⟨Z512,Z6816,Z512,Z512⟩,Z1564,(R Z2881 u64 64),Z5044⟩,⟨⟨Z743,(R Z7201 u64 64),Z743,Z743⟩,(R u117 (R u109 Z1905 109) 117),(R u57 (R u53 Z3116 53) 57),(R (R Z5320 u91 91) u112 112)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7450 u47 47) u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2242,Z3591,(R (R (R Z5618 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z251,Z6378,Z251,Z251⟩,⟨Z1358,(R Z7796 u64 64),Z1358,Z1358⟩,(R u53 Z2735 53),(R Z4352 u91 91)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z6878 u47 47) u111 111),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,(R (R Z1602 u91 91) u96 96),(R u121 Z2943 121),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z7280 u47 47) u111 111),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1964,(R (R Z3234 u47 47) u64 64),(R (R (R Z5434 u32 32) u91 91) u96 96)⟩,⟨⟨Z1119,(R (R Z7483 u47 47) u111 111),Z1119,Z1119⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3684,(R (R Z5642 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,(R (R Z7620 u47 47) u111 111),Z1172,Z1172⟩,(R u57 (R u53 Z2518 53) 57),Z3801⟩,⟨⟨(R u4 Z340 4),(R (R Z6618 u47 47) u111 111),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1474,(R (R (R Z7850 u47 47) u64 64) u111 111),Z1474,Z1474⟩,(R u53 Z2761 53),Z4548⟩,⟨⟨(R u14 Z655 14),(R (R Z6968 u47 47) u111 111),(R u14 Z655 14),(R u14 Z655 14)⟩,Z1803,(R u57 Z3002 57),Z5223⟩,⟨⟨(R Z967 u91 91),(R (R Z7385 u47 47) u111 111),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2032,Z3380,(R (R Z5518 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6022,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1235,(R Z7696 u64 64),Z1235,Z1235⟩,Z2639,Z3862⟩,⟨⟨(R u68 Z378 68),Z6725,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u14 Z1517 14),(R u53 Z2819 53),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z711,Z7176,Z711,Z711⟩,(R u4 Z1837 4),Z3092,Z5252⟩,⟨⟨(R u68 Z1006 68),(R (R Z7431 u47 47) u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u106 (R Z2183 u105 105) 106),Z3540,(R (R (R Z5591 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6294,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1316,(R (R Z7760 u47 47) u111 111),Z1316,Z1316⟩,(R Z2714 u120 120),Z4076⟩,⟨⟨Z526,Z6825,Z526,Z526⟩,Z1568,(R u57 Z2914 57),Z5061⟩,⟨⟨(R Z755 u111 111),Z7243,(R Z755 u111 111),(R Z755 u111 111)⟩,(R u117 (R u109 Z1914 109) 117),(R Z3180 u64 64),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),Z7459,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2264 u42 42),Z3596,(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6442,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1398,(R Z7814 u64 64),Z1398,Z1398⟩,(R u117 Z2740 117),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z6883 u64 64),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,(R u65 Z1689 65),(R u57 Z2948 57),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z7287 u47 47) u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1974,(R (R Z3261 u111 111) u125 125),(R (R (R Z5441 u32 32) u91 91) u96 96)⟩,⟨⟨Z1126,(R (R (R Z7487 u47 47) u64 64) u111 111),Z1126,Z1126⟩,Z2362,Z3725,(R (R Z5646 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5838 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,(R (R Z7649 u47 47) u111 111),Z1180,Z1180⟩,(R u121 (R u117 Z2551 117) 121),Z3826⟩,⟨⟨(R u4 Z347 4),(R (R Z6661 u47 47) u111 111),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1495 u125 125),(R u117 Z2785 117),Z4604⟩,⟨⟨(R u14 Z662 14),(R Z6981 u64 64),(R u14 Z662 14),(R u14 Z662 14)⟩,Z1814,(R u57 Z3012 57),Z5230⟩,⟨⟨(R u4 Z973 4),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2060,Z3390,(R Z5528 u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6078,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1268 121),Z7721,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2663 u123 123),Z3875⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z6781,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1533,(R u117 Z2843 117),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨Z722,Z7191,Z722,Z722⟩,(R u68 Z1854 68),Z3097,Z5263⟩,⟨⟨(R u68 Z1013 68),Z7435,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2198,Z3566,(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6322,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u74 Z1322 74),(R (R Z7766 u47 47) u111 111),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R Z2718 u120 120),Z4192⟩,⟨⟨(R Z544 u91 91),Z6846,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1572,(R u57 Z2920 57),(R (R (R Z5089 u32 32) u91 91) u96 96)⟩,⟨⟨(R u14 Z760 14),(R (R Z7254 u47 47) u111 111),(R u14 Z760 14),(R u14 Z760 14)⟩,Z1937,Z3200,(R (R (R Z5348 u32 32) u96 96) u120 120)⟩,⟨⟨Z1087,Z7464,Z1087,Z1087⟩,(R u106 Z2271 106),Z3641,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨Z303,Z6494,Z303,Z303⟩,⟨Z1436,(R (R Z7824 u47 47) u111 111),Z1436,Z1436⟩,(R u117 Z2745 117),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u68 Z590 68),(R (R Z6914 u47 47) u111 111),(R u68 Z590 68),(R u68 Z590 68)⟩,(R Z1734 u42 42),(R u57 Z2955 57),(R Z5176 u112 112)⟩,⟨⟨Z882,Z7295,Z882,Z882⟩,Z1984,(R (R Z3312 u96 96) u120 120),(R (R Z5474 u91 91) u112 112)⟩,⟨⟨Z1132,(R Z7511 u64 64),Z1132,Z1132⟩,(R u109 (R u106 Z2379 106) 109),Z3759,(R (R Z5650 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5970,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1203 u32 32),Z7661,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2582,Z3830⟩,⟨⟨(R u68 Z361 68),(R (R Z6678 u47 47) u111 111),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1499 u125 125),(R u117 Z2789 117),(R Z4672 u112 112)⟩,⟨⟨(R u14 Z672 14),(R Z7008 u64 64),(R u14 Z672 14),(R u14 Z672 14)⟩,Z1818,Z3052,(R (R (R Z5240 u32 32) u96 96) u112 112)⟩,⟨⟨(R u4 Z982 4),Z7413,(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R Z2081 u112 112) u120 120),Z3452,(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z6222 u47 47) u111 111),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R Z7729 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2668,Z3879⟩,⟨⟨(R u65 Z430 65),Z6791,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2847 117),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z734,Z7196,Z734,Z734⟩,(R u68 Z1864 68),(R Z3101 u123 123),(R Z5293 u112 112)⟩,⟨⟨(R u53 Z1027 53),Z7442,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R (R Z2238 u105 105) u111 111) u123 123),Z3579,(R (R (R Z5604 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z6338 u47 47) u111 111),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1336,Z7785,Z1336,Z1336⟩,(R u53 Z2725 53),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u4 Z555 4),(R Z6862 u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1595,(R u57 Z2928 57),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7272,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z1947,(R Z3209 u125 125),(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨⟨Z1100,Z7475,Z1100,Z1100⟩,(R Z2293 u112 112),Z3672,(R (R Z5638 u32 32) u96 96)⟩⟩,⟨⟨⟨Z328,Z6550,Z328,Z328⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z7834 u47 47) u111 111),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R (R u117 Z2752 117) u125 125),Z4472⟩,⟨⟨(R u109 Z638 109),Z6933,(R u109 Z638 109),(R u109 Z638 109)⟩,Z1750,(R u121 Z2977 121),Z5197⟩,⟨⟨(R Z911 u66 66),(R (R Z7340 u47 47) u111 111),(R Z911 u66 66),(R Z911 u66 66)⟩,(R Z2003 u47 47),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5493 u91 91) u112 112)⟩,⟨⟨Z1146,Z7572,Z1146,Z1146⟩,Z2467,Z3776,Z5657⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16400 ok16400)
