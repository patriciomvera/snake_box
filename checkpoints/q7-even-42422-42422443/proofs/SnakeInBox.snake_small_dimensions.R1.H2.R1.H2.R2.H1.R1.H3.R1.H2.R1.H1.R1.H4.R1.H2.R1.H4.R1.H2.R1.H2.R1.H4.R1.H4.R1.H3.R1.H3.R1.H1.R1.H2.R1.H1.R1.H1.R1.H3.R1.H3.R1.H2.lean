import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s21689 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 126452897726548) (lf 286727) (lf 286727)) (node (lf 9002857885867424759972) (lf 113255335444534) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1859747) (lf 990906276626694156) (lf 1859747) (lf 1859747)) (lf 3178773)) (node (node (lf 9961593105863934074886) (lf 837768490630152220) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 13356277955) (lf 12483035194) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 7674692292762348781588) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599)) (node (node (lf 122056126677134) (lf 1144050653250650140) (lf 122056126677134) (lf 122056126677134)) (node (lf 12249124497688531337228) (lf 138546787385428) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057660081) (lf 122060555976740) (lf 132507057660081) (lf 132507057660081)) (lf 8925921308)) (node (node (lf 15906250917) (lf 98962489393204) (lf 15906250917) (lf 15906250917)) (node (lf 12544308436063486623764) (lf 138003474448404) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783959) (lf 120959432949822) (lf 17114783959) (lf 17114783959)) (lf 102258474139653))) (node (node (node (lf 1335435) (lf 1135024762902249558) (lf 1335435) (lf 1335435)) (node (lf 66524279136309) (lf 1117010363385823286) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003074083391570215076) (lf 84671925010446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407)) (node (node (lf 10403094675) (lf 102261024309276) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 9372026955618059157562) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 91269531746326) (lf 1941613) (lf 1941613)) (lf 3506533)) (node (node (lf 1368103) (lf 7527109347266800336942) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1135024762163822678) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 108862791794726) (lf 2023669) (lf 2023669)) (lf 810743599364210734)) (node (node (lf 91277957943850287122169894) (lf 8855364995867386429492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653068487) (lf 138003474677808) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121530463204868280) (lf 999917877820325958) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 138546787041287))) (node (node (node (lf 319495) (lf 136347495694343) (lf 319495) (lf 319495)) (node (lf 94905178124557991190806554) (lf 1080990361923141686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243941) (lf 101164599672846) (lf 62129454243941) (lf 62129454243941)) (lf 3178809)) (node (node (lf 98966046916740) (lf 1144027563506122780) (lf 98966046916740) (lf 98966046916740)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 1941709) (lf 14899396630) (lf 1941709) (lf 1941709)) (lf 3391859)) (node (node (lf 3288670245) (lf 9371873826633658515502) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125265038) (lf 139653278580836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 114361021104176) (lf 2007157) (lf 2007157)) (lf 1080959577006932014)) (node (node (lf 16174686383) (lf 9150548929844295155764) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 16845946950) (lf 66526963769417) (lf 66526963769417)) (lf 1139548161054572732) (lf 1080966174210916410))) (node (node (node (lf 109962438164612) (lf 1135039055815114757) (lf 109962438164612) (lf 109962438164612)) (node (lf 16980091067) (lf 9298086856935755857978) (lf 16980091067) (lf 16980091067)) (node (lf 136904835899561) (lf 127552879132686) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)) (node (node (lf 12550627475) (lf 16912449564) (lf 12550627475) (lf 12550627475)) (node (lf 14564270277) (lf 136353267253326) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 14899429402) (lf 17114718439) (lf 17114718439)) (lf 3441021)) (node (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118984) (lf 1144052852273938528) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443547829) (lf 14765457464) (lf 16443547829) (lf 16443547829)) (lf 12080021509)) (node (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 140202699579599) (lf 6051198665889813790732) (lf 140202699579599) (lf 140202699579599)) (lf 3416479) (lf 113258623926350)))) (node (node (node (node (lf 286739) (lf 136347495596039) (lf 286739) (lf 286739)) (node (lf 9002857885867424645268) (lf 1135020364117164086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 107598678076773038304280644) (lf 14765096972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326229)) (node (node (lf 1140973581) (lf 1116991671687872540) (lf 1140973581) (lf 1140973581)) (node (lf 8338874188302428700867) (lf 136351925076026) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 120956211675156) (lf 1941707) (lf 1941707)) (lf 3342681)) (node (node (lf 11476967587) (lf 98967723868206) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 1144046255204073556) (lf 130306155323589) (lf 130306155323589)) (node (lf 8892402629997261095088) (lf 990888686185218086) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 8926167068)) (node (node (lf 846773498378748044) (lf 7600896326860307644468) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 48934106587159) (lf 16845553686) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164312) (lf 1044953867785797694) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 112159112134710))) (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (node (lf 94300641405253634983526424) (lf 15301640246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 108203214782563847118798886) (lf 90169483231246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943)) (node (node (lf 14161207443) (lf 1144016568389681180) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821732469624815622) (lf 13690896460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 101165136543766) (lf 8389501029) (lf 8389501029)) (lf 3457383)) (node (node (lf 88859811120685952419553286) (lf 8855274920576303972398) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912858300559) (lf 9298276023513268551766) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 14899527718) (lf 2007219) (lf 2007219)) (lf 837765197262700590)) (node (node (lf 1071953480082866342) (lf 963869282075836468) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191327264458147414166) (lf 15235219512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 14765654096) (lf 2072827) (lf 2072827)) (lf 918836587491065914))) (node (node (node (lf 1368199) (lf 1035953267547095140) (lf 1368199) (lf 1368199)) (node (lf 9224218816401005428890) (lf 1144046255204073526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66528037642341) (lf 103363622961166) (lf 66528037642341) (lf 66528037642341)) (lf 3309881)) (node (node (lf 84023517546404981246148614) (lf 136347495596060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7047028807) (lf 1117005965339295822) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 999895884634652698) (lf 7584211023) (lf 7584211023)) (lf 3252619)) (node (node (lf 7046832169) (lf 1035923578652622894) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434573) (lf 139653412798566) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 14899609648) (lf 8121131061) (lf 8121131061)) (lf 1135002772669693998)) (node (node (lf 1974449) (lf 125356405981236) (lf 1974449) (lf 1974449)) (node (lf 103972048137830297584074776) (lf 122060287008856) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902529086) (lf 1144016568860000314))) (node (node (node (lf 9597722763) (lf 1135043454465704056) (lf 9597722763) (lf 9597722763)) (node (lf 34638576148527) (lf 102261024522298) (lf 34638576148527) (lf 34638576148527)) (node (lf 9150666052579048063144) (lf 7674584206371291693076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490125)) (node (node (lf 33537051025429) (lf 138546787385372) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638143177) (lf 9298239990318203011150) (lf 15638143177) (lf 15638143177)) (node (lf 17114718383) (lf 999895885305741348) (lf 17114718383) (lf 17114718383)) (lf 3359103)) (node (node (lf 1532075) (lf 1080959575597514798) (lf 1532075) (lf 1532075)) (node (lf 1728595) (lf 9372081021903331885156) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 107764756545596) (lf 8121147479) (lf 8121147479)) (lf 98964972765236)) (node (node (lf 31339638464533) (lf 9372080995515052818484) (lf 31339638464533) (lf 31339638464533)) (node (lf 139652943757518) (lf 990883186882166796) (lf 139652943757518) (lf 139652943757518)) (lf 3211529) (lf 1080977169327194190)))) (node (node (node (node (lf 1204357) (lf 139647037456468) (lf 1204357) (lf 1204357)) (node (lf 65424767508503) (lf 6443139126) (lf 65424767508503) (lf 65424767508503)) (node (lf 107598678076771388835266596) (lf 999880490666328078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277079)) (node (node (lf 5435957261) (lf 117653515976732) (lf 5435957261) (lf 5435957261)) (node (lf 97926681079912863791333380) (lf 1080966172667281466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958091) (lf 114359142055956) (lf 1958091) (lf 1958091)) (lf 3440993)) (node (node (lf 1351717) (lf 9371756733043346669614) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 125358687682646) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 7674674288259443916838) (lf 974965) (lf 974965)) (lf 125353251864604)) (node (node (lf 1062952877562298508) (lf 8855274923874838855732) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 103367511405016791359471638) (lf 124809469181978) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496542763149099064) (lf 15570108478) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 1105974))) (node (node (node (lf 303109) (lf 16912449541) (lf 303109) (lf 303109)) (node (lf 16711622837) (lf 16912449590) (lf 16711622837) (lf 16711622837)) (node (lf 128108608413863) (lf 8560036925811680657422) (lf 128108608413863) (lf 128108608413863)) (lf 3260721)) (node (node (lf 46731190509587) (lf 1135019264605519900) (lf 46731190509587) (lf 46731190509587)) (node (lf 127007486173379) (lf 117661435084876) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980517101) (lf 936831191234363414) (lf 16980517101) (lf 16980517101)) (lf 3457387)) (node (node (lf 1035920284480454790) (lf 7600977388355065577518) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131406606508239) (lf 15435874400) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023603) (lf 101166881374256) (lf 2023603) (lf 2023603)) (lf 95666572001326)) (node (node (lf 1071952929991475342) (lf 1116991671688134708) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 12617277500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 14765719640) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 12483338298))) (node (node (node (lf 598057) (lf 1135032459349426276) (lf 598057) (lf 598057)) (node (lf 68723570860085) (lf 7600977394952135344186) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807751488355205353373736) (lf 107761669537806) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473723)) (node (node (lf 3825410071) (lf 117654187327516) (lf 3825410071) (lf 3825410071)) (node (lf 5973352521) (lf 8486466157483194499150) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 990895282449776666) (lf 7449927727) (lf 7449927727)) (lf 3449251)) (node (node (lf 12416524455) (lf 1144009971320127534) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192777) (lf 138555109113976) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564565) (lf 990895284463042616) (lf 7852564565) (lf 7852564565)) (lf 98964972421172)) (node (node (lf 3959857203) (lf 138550545711156) (lf 3959857203) (lf 3959857203)) (node (lf 136354006221000) (lf 16846094424) (lf 136354006221000) (lf 136354006221000)) (lf 1148555360443678942) (lf 1026932874152804428))) (node (node (node (lf 11476885643) (lf 1144052852877934716) (lf 11476885643) (lf 11476885643)) (node (lf 12685090993) (lf 1116994970223018042) (lf 12685090993) (lf 12685090993)) (node (lf 9150666052578913616040) (lf 91269397528596) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342675)) (node (node (lf 1269903) (lf 1144039658134208540) (lf 1269903) (lf 1269903)) (node (lf 13758980291) (lf 786516) (lf 13758980291) (lf 13758980291)) (node (lf 62129722499121) (lf 101166076067876) (lf 62129722499121) (lf 62129722499121)) (lf 3473791)) (node (node (lf 12550758563) (lf 9371981913024715604014) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 9372081028500401651824) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 990910677894496316) (lf 8523800631) (lf 8523800631)) (lf 1035926879268028468)) (node (node (lf 93091568007182266614972436) (lf 963872580610506806) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 193520556769360) (lf 990893082486964236) (lf 193520556769360) (lf 193520556769360)) (lf 3326217) (lf 1135020364855738446)))) (node (node (node (node (lf 1204359) (lf 1035945571099918422) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855638) (lf 14362001462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003074085041039229124) (lf 999881590177972238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277083)) (node (node (lf 1812111379) (lf 138546787041308) (lf 1812111379) (lf 1812111379)) (node (lf 8412634141899923931268) (lf 9298185936127558189114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 14899380244) (lf 2056395) (lf 2056395)) (lf 3375461)) (node (node (lf 12148088997) (lf 1080959575597170734) (lf 12148088997) (lf 12148088997)) (node (lf 8707800064226900869260) (lf 138552827412566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 891803990382592038) (lf 974931) (lf 974931)) (lf 136348368306204)) (node (node (lf 26941189316623) (lf 112162266251316) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653084887) (lf 138003474579492) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521933528) (lf 14899773508) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 131950321729590))) (node (node (node (lf 1351813) (lf 17046757502) (lf 1351813) (lf 1351813)) (node (lf 34638710399003) (lf 131948912312374) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076870068535266394278) (lf 8560081961807954444302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565)) (node (node (lf 83418980840614172431630340) (lf 1026933971449659420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8486430125394151096454) (lf 1026932871938179148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 999913476552523798) (lf 15906676941) (lf 15906676941)) (lf 3441009)) (node (node (lf 2751782949) (lf 927837186387722286) (lf 2751782949) (lf 2751782949)) (node (lf 131406606491847) (lf 17046683744) (lf 131406606491847) (lf 131406606491847)) (node (lf 1859795) (lf 120958090723376) (lf 1859795) (lf 1859795)) (lf 95666572099630)) (node (node (lf 1369121227842846736) (lf 963869282746941492) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332287348809) (lf 16846127166) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 15571058792) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1026922978548154426))) (node (node (node (lf 1646727) (lf 1080990363332509798) (lf 1646727) (lf 1646727)) (node (lf 1548475) (lf 7896134307331279798330) (lf 1548475) (lf 1548475)) (node (lf 132506789404873) (lf 118756785979406) (lf 132506789404873) (lf 132506789404873)) (lf 3178821)) (node (node (lf 5973155865) (lf 786460) (lf 5973155865) (lf 5973155865)) (node (lf 14027399367) (lf 13825212494) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 990906277566218266) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 15637749925) (lf 9298122879135705120814) (lf 15637749925) (lf 15637749925)) (node (lf 132505178595533) (lf 1144039658134208608) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712114405) (lf 107764488110136) (lf 16712114405) (lf 16712114405)) (lf 927840488210939956)) (node (node (lf 12148170915) (lf 1135006070466150452) (lf 12148170915) (lf 12148170915)) (node (lf 1810636) (lf 15571116136) (lf 1810636) (lf 1810636)) (lf 1148555360443678942) (lf 1135019265209892940))) (node (node (node (lf 112159649513604) (lf 1116988373152940060) (lf 112159649513604) (lf 112159649513604)) (node (lf 12617973936) (lf 963872581281824826) (lf 12617973936) (lf 12617973936)) (node (lf 892971) (lf 7674674278363839266836) (lf 892971) (lf 892971)) (lf 3473749)) (node (node (lf 1826959) (lf 1117024657037197340) (lf 1826959) (lf 1826959)) (node (lf 1679437) (lf 16643981396) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 11006361636) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 136348368306183)) (node (node (lf 11476967565) (lf 9372062977818008420398) (lf 11476967565) (lf 11476967565)) (node (lf 48933972254741) (lf 15234859020) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 14765490236) (lf 17114800375) (lf 17114800375)) (lf 1135006070465789957)) (node (node (lf 103916265447573) (lf 1116994970222805046) (lf 103916265447573) (lf 103916265447573)) (node (lf 811043) (lf 120955674804236) (lf 811043) (lf 811043)) (lf 3244303) (lf 125353251864660))))) (node (node (node (node (node (lf 155659) (lf 131950321729620) (lf 155659) (lf 155659)) (node (lf 9002857885867424759956) (lf 963883575726948406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 9961593105863866925062) (lf 12080021532) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 13624713411) (lf 125356808634426) (lf 13624713411) (lf 13624713411)) (node (lf 1958125) (lf 8560136008302017871892) (lf 1958125) (lf 1958125)) (lf 3490135)) (node (node (lf 1335331) (lf 1144052852273938460) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 139646433230932) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 14765293604) (lf 132506789224625) (lf 132506789224625)) (lf 102258473926661)) (node (node (lf 15906250893) (lf 1080962874132054068) (lf 15906250893) (lf 15906250893)) (node (lf 12544308434414017740820) (lf 124809469132820) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781975) (lf 13288128574) (lf 16577781975) (lf 16577781975)) (lf 102263507337270))) (node (node (node (lf 1597579) (lf 1106016) (lf 1597579) (lf 1597579)) (node (lf 66524279136297) (lf 1135024762163740726) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 7674584203072756809742) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 12013707411) (lf 1080966172666970140) (lf 12013707411) (lf 12013707411)) (node (lf 56630687948871) (lf 9372062984415078187066) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 96767089967126) (lf 7584194661) (lf 7584194661)) (lf 3359079)) (node (node (lf 56628540203047) (lf 7600896323561772761134) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 1144031961552781398) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 114360350015526) (lf 2056437) (lf 2056437)) (lf 95666437537838)) (node (node (lf 97318524510375) (lf 9150512901047276126260) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609976533143) (lf 15235153968) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 14765572166) (lf 1024123) (lf 1024123)) (lf 138547525812278))) (node (node (node (lf 581639) (lf 138546787385349) (lf 581639) (lf 581639)) (node (lf 1126003273486450858) (lf 1135033558256894006) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 66527500755045) (lf 990895281644470286) (lf 66527500755045) (lf 66527500755045)) (lf 3211577)) (node (node (lf 12080816260) (lf 117653516222492) (lf 12080816260) (lf 12080816260)) (node (lf 4899528773) (lf 963883575726997582) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999)) (lf 3424627)) (node (node (lf 3825541157) (lf 963865983540953134) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092016033906830) (lf 131956831289446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 118759067680816) (lf 8389599349) (lf 8389599349)) (lf 1116988374025961518)) (node (node (lf 16174686383) (lf 9298122882434240004148) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 1044959922079203408) (lf 66526963769369) (lf 66526963769369)) (lf 1139548160517701820) (lf 1116994971095728186))) (node (node (node (lf 1006739467) (lf 1135039056419192944) (lf 1006739467) (lf 1006739467)) (node (lf 1548469) (lf 9371873833230728282170) (lf 1548469) (lf 1548469)) (node (lf 136905372803273) (lf 82473304375316) (lf 136905372803273) (lf 136905372803273)) (lf 3211591)) (node (node (lf 12550627467) (lf 17046683676) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 138552290541646) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 127553684439066) (lf 16040911055) (lf 16040911055)) (lf 3473789)) (node (node (lf 3959808043) (lf 139649654702126) (lf 3959808043) (lf 3959808043)) (node (lf 131955422773452) (lf 9371981942711529554020) (lf 131955422773452) (lf 131955422773452)) (node (lf 2023543) (lf 14899675192) (lf 2023543) (lf 2023543)) (lf 12080685108)) (node (node (lf 31339638579221) (lf 9371981916323250487348) (lf 31339638579221) (lf 31339638579221)) (node (lf 14967038159) (lf 990873291277369356) (lf 14967038159) (lf 14967038159)) (lf 3514795) (lf 113258758144078)))) (node (node (node (node (lf 548899) (lf 138547391594580) (lf 548899) (lf 548899)) (node (lf 34638441930791) (lf 1144027563506122806) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598678076773038304280612) (lf 14899314700) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391)) (node (node (lf 3288473615) (lf 1144013269854748700) (lf 3288473615) (lf 3288473615)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 9932619796) (lf 1941675) (lf 1941675)) (lf 3318163)) (node (node (lf 12013838499) (lf 810743596881182766) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 1144050653250650196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919390896) (lf 999895885439959078) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1105948)) (node (node (lf 1062952877965000868) (lf 837768492375031860) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 48934106488855) (lf 1022425977399590938) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 14496235582) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 113258757996598))) (node (node (node (lf 7158066364012550996100) (lf 16107217008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11511308765289750265880) (lf 15435874358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 108203214782563297027211302) (lf 7674593210272011567118) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327)) (node (node (lf 12013756563) (lf 927853678659469340) (lf 12013756563) (lf 12013756563)) (node (lf 118211393167559) (lf 112156629172300) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693645) (lf 846759197478977558) (lf 7315693645) (lf 7315693645)) (lf 3178857)) (node (node (lf 127005338427555) (lf 9150422825756193669166) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609573945543) (lf 9372062999808240975958) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056439) (lf 127554489745446) (lf 2056439) (lf 2056439)) (lf 918829990421299246)) (node (node (lf 8781442908838841073806) (lf 12080283700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 16845832248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 14899871824) (lf 2089211) (lf 2089211)) (lf 927843786745823290))) (node (node (node (lf 1630343) (lf 1080989263820882020) (lf 1630343) (lf 1630343)) (node (lf 1126002723126591642) (lf 1135043453861691446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500738601) (lf 120955809021966) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)) (node (node (lf 10256777044238889312262) (lf 138546787287068) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 5436416069) (lf 1144027563506171982) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 96767358402586) (lf 7584210991) (lf 7584210991)) (lf 3375481)) (node (node (lf 7046897705) (lf 1080959575597416494) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 136355548954736) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 127555160834096) (lf 8389566565) (lf 8389566565)) (lf 1144009971790233646)) (node (node (lf 16174686377) (lf 126455917625396) (lf 16174686377) (lf 16174686377)) (node (lf 136903762043081) (lf 122060287205464) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884832141374) (lf 1144016568994218042))) (node (node (node (lf 10403029131) (lf 1135043454599921784) (lf 10403029131) (lf 10403029131)) (node (lf 69823216705591) (lf 1026922976333430842) (lf 69823216705591) (lf 69823216705591)) (node (lf 8855486620552901755048) (lf 990882087907393556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457359)) (node (node (lf 33537051025421) (lf 1035953265466703900) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663051) (lf 9372062995410194464846) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 96768029491236) (lf 16040714415) (lf 16040714415)) (lf 3383707)) (node (node (lf 1400971) (lf 1144009971320225838) (lf 1400971) (lf 1400971)) (node (lf 5839167571) (lf 9372026979807314968678) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 108864268189756) (lf 8121147447) (lf 8121147447)) (lf 1026919677798285317)) (node (node (lf 33538661720085) (lf 918836583665713206) (lf 33538661720085) (lf 33538661720085)) (node (lf 193520556769360) (lf 990888684440387596) (lf 193520556769360) (lf 193520556769360)) (lf 3227913) (lf 1117005966346223694)))) (node (node (node (node (lf 1335429) (lf 117654187327495) (lf 1335429) (lf 1335429)) (node (lf 34638307680279) (lf 126450682986550) (lf 34638307680279) (lf 34638307680279)) (node (lf 130307766132933) (lf 8559955861018387841038) (lf 130307766132933) (lf 130307766132933)) (lf 3293463)) (node (node (lf 5436219409) (lf 442396) (lf 5436219409) (lf 5436219409)) (node (lf 97926681115941660810297348) (lf 1135009369001033786) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958059) (lf 118757188632596) (lf 1958059) (lf 1958059)) (lf 3473761)) (node (node (lf 10773132748219717271556) (lf 927837185984872494) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130306960629901) (lf 126458199326806) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 101166210285606) (lf 958547) (lf 958547)) (lf 125353386082332)) (node (node (lf 1062952877964951692) (lf 9297996781644673400884) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12618104419007622332438) (lf 1044959918455324698) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775456473) (lf 114362363281476) (lf 136905775456473) (lf 136905775456473)) (lf 9060483126))) (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (node (lf 16711622825) (lf 17046683702) (lf 16711622825) (lf 16711622825)) (node (lf 131407143297191) (lf 91268994875406) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)) (node (node (lf 46732801187861) (lf 1144026463994478620) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023044291) (lf 131955086458956) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177933) (lf 10066837526) (lf 16175177933) (lf 16175177933)) (lf 3285391)) (node (node (lf 1035923583082487942) (lf 918829987132964910) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 122609573945487) (lf 16107044960) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056419) (lf 990895283926171696) (lf 2056419) (lf 2056419)) (lf 963865986829303854)) (node (node (lf 1450033) (lf 1135006070466052148) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 15235252284) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 14899937368) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 12483354682))) (node (node (node (lf 79791760605869320014184452) (lf 1144039658604183652) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 68723570860061) (lf 112162668904506) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789404901) (lf 990900779202691086) (lf 132506789404901) (lf 132506789404901)) (lf 3522875)) (node (node (lf 5972893719) (lf 1026938369496236060) (lf 5972893719) (lf 5972893719)) (node (lf 7047094345) (lf 8855401038958056620110) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 103364428267546) (lf 8523735119) (lf 8523735119)) (lf 3506553)) (node (node (lf 15637749927) (lf 117659421818926) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192721) (lf 139654620758136) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564533) (lf 103366441533496) (lf 7852564533) (lf 7852564533)) (lf 837768490630152197)) (node (node (lf 3959873587) (lf 139650057355316) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221000) (lf 1859804) (lf 136354006221000) (lf 136354006221000)) (lf 140204511772910) (lf 1035940073407561804))) (node (node (node (lf 13624369291) (lf 95661135872028) (lf 13624369291) (lf 13624369291)) (node (lf 1548473) (lf 1135009369000935482) (lf 1548473) (lf 1548473)) (node (lf 909421) (lf 990888684977258516) (lf 909421) (lf 909421)) (lf 3375445)) (node (node (lf 1826971) (lf 1080990361923141660) (lf 1826971) (lf 1826971)) (node (lf 13758980235) (lf 15301640276) (lf 13758980235) (lf 13758980235)) (node (lf 62129454063665) (lf 7674692301558441803812) (lf 62129454063665) (lf 62129454063665)) (lf 3506559)) (node (node (lf 12550758539) (lf 9298239972726016966702) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369477) (lf 1022401787203895308) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 999917877149237308) (lf 7986798679) (lf 7986798679)) (lf 1080962875541815348)) (node (node (lf 93091568025196665124454420) (lf 102261024309302) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 827491) (lf 101164465455116) (lf 827491) (lf 827491)) (lf 3195149) (lf 1144027564110495822)))) (node (node (node (node (lf 1335431) (lf 1117010363385823239) (lf 1335431) (lf 1335431)) (node (lf 93696104703966975552176150) (lf 117654187327542) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003074085041039229092) (lf 82472901722126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173)) (node (node (lf 1812127763) (lf 139646432886812) (lf 1812127763) (lf 1812127763)) (node (lf 1026930679425286276) (lf 9371972912422530613306) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056363) (lf 127553281785876) (lf 2056363) (lf 2056363)) (lf 3391845)) (node (node (lf 15369314469) (lf 1116988373153005614) (lf 15369314469) (lf 15369314469)) (node (lf 8707854109071898132620) (lf 139652339056726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 936839987327385638) (lf 974899) (lf 974899)) (lf 138547391594524)) (node (node (lf 34637904994319) (lf 9371864822732938641460) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415303) (lf 15235072038) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933496) (lf 127556503011396) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 136348368306230))) (node (node (node (lf 1613957) (lf 125353251864672) (lf 1613957) (lf 1613957)) (node (lf 33539064422427) (lf 138546787385398) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076843046387410583718) (lf 96766553096206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522869)) (node (node (lf 98966046916740) (lf 1035941170838618140) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 1080976068271931468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 114359276273686) (lf 1941733) (lf 1941733)) (lf 3457393)) (node (node (lf 3288670247) (lf 7896134300734210031662) (lf 3288670247) (lf 3288670247)) (node (lf 8191291231262545068174) (lf 126459138850916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859763) (lf 11811668016) (lf 1859763) (lf 1859763)) (lf 1026916381478387758)) (node (node (lf 11216124826914795094032) (lf 8412679166894570913844) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769431) (lf 1859646) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436585663037500) (lf 15571075176) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 1035930177802911802))) (node (node (node (lf 1384581) (lf 1117019160351539302) (lf 1384581) (lf 1384581)) (node (lf 16980091067) (lf 113262180548666) (lf 16980091067) (lf 16980091067)) (node (lf 132506789404841) (lf 122060555796494) (lf 132506789404841) (lf 132506789404841)) (lf 3195205)) (node (node (lf 32437539397651) (lf 15301640220) (lf 32437539397651) (lf 32437539397651)) (node (lf 14564270279) (lf 125358150811726) (lf 14564270279) (lf 14564270279)) (node (lf 17114734831) (lf 114359544709146) (lf 17114734831) (lf 17114734831)) (lf 3375485)) (node (node (lf 12416589993) (lf 11677728814) (lf 12416589993) (lf 12416589993)) (node (lf 132505178595529) (lf 1135039055815114848) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712114357) (lf 990906279579484216) (lf 16712114357) (lf 16712114357)) (lf 98964972666932)) (node (node (lf 12550824099) (lf 8486529193584326639668) (lf 12550824099) (lf 12550824099)) (node (lf 2064605) (lf 990869992742436876) (lf 2064605) (lf 2064605)) (lf 3162371) (lf 1144026464464650316))) (node (node (node (lf 1171471) (lf 1135002771930857500) (lf 1171471) (lf 1171471)) (node (lf 1597507) (lf 8855401027962940342330) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 990893083023835156) (lf 909411) (lf 909411)) (lf 3490133)) (node (node (lf 14966546583) (lf 1135039055815114780) (lf 14966546583) (lf 14966546583)) (node (lf 44535388872717) (lf 16912449620) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488242360368) (lf 8560172045895129923620) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 95666437472284)) (node (node (lf 12684976269) (lf 9372080992216517935150) (lf 12684976269) (lf 12684976269)) (node (lf 64327135043605) (lf 15234875406) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 1044957171957956668) (lf 16712130791) (lf 16712130791)) (lf 1135006071070359604)) (node (node (lf 101716973625493) (lf 1135009369000722486) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876195) (lf 9395748876) (lf 1876195) (lf 1876195)) (lf 3260687) (lf 125351037140999))))) (node (node (node (node (node (lf 286731) (lf 131950455947348) (lf 286731) (lf 286731)) (node (lf 9002839869819446395028) (lf 13825065014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64328477483077) (lf 122060555780108) (lf 64328477483077) (lf 64328477483077)) (lf 3227925)) (node (node (lf 13892968591) (lf 98962489376796) (lf 13892968591) (lf 13892968591)) (node (lf 14161584323) (lf 126456320278586) (lf 14161584323) (lf 14161584323)) (node (lf 1941731) (lf 103364025614356) (lf 1941731) (lf 1941731)) (lf 3178841)) (node (node (lf 2617548835) (lf 6862999539014284247086) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 1144039658134208596) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367919587536) (lf 14899511332) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 112155286536197)) (node (node (lf 12684927117) (lf 1135006070465806388) (lf 12684927117) (lf 12684927117)) (node (lf 12544308436063486509076) (lf 1022401787874983958) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 120960238354494) (lf 2039929) (lf 2039929)) (lf 102258474139655))) (node (node (node (lf 1335443) (lf 15435874309) (lf 1335443) (lf 1335443)) (node (lf 66524279136281) (lf 1144031961552699446) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731273252903) (lf 999889286759481358) (lf 57731273252903) (lf 57731273252903)) (lf 3260711)) (node (node (lf 14161191059) (lf 1116994970222805020) (lf 14161191059) (lf 14161191059)) (node (lf 98530627489893313900199942) (lf 9372080998813587701818) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 6936804516513626652694) (lf 8389533805) (lf 8389533805)) (lf 3408231)) (node (node (lf 88858040197222780681601030) (lf 102266258800686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920481182758551622) (lf 9298194958719975735382) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007267) (lf 122060555993126) (lf 2007267) (lf 2007267)) (lf 95666571755566)) (node (node (lf 131403519221927) (lf 9298086853637220974644) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116066455) (lf 16845766704) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 14899789894) (lf 1040507) (lf 1040507)) (lf 139646903238710))) (node (node (node (lf 1171591) (lf 139646903238752) (lf 1171591) (lf 1171591)) (node (lf 1126003273486450842) (lf 1144040757645852726) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731273498665) (lf 999902480899211278) (lf 57731273498665) (lf 57731273498665)) (lf 3227961)) (node (node (lf 10256632912558071889926) (lf 688156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5436416071) (lf 13825114190) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 91269800181786) (lf 7584211047) (lf 7584211047)) (lf 3506547)) (node (node (lf 7046766629) (lf 11677630510) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 136354877866086) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 122060556075056) (lf 8121131109) (lf 8121131109)) (lf 1116988374160179246)) (node (node (lf 1450153) (lf 9371909858729212428340) (lf 1450153) (lf 1450153)) (node (lf 103971162662587912732344344) (lf 15235416144) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9335178535360133824700) (lf 1135009369605242938))) (node (node (node (lf 1812045835) (lf 1135039056553410672) (lf 1812045835) (lf 1812045835)) (node (lf 16980091061) (lf 963872580610719802) (lf 16980091061) (lf 16980091061)) (node (lf 136905372803241) (lf 84672327663636) (lf 136905372803241) (lf 136905372803241)) (lf 3260743)) (node (node (lf 102264984453258) (lf 126450683084828) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564335817) (lf 9150621001731984375886) (lf 14564335817) (lf 14564335817)) (node (lf 16040911023) (lf 7674593222366639472676) (lf 16040911023) (lf 16040911023)) (lf 3506557)) (node (node (lf 1433771) (lf 1026916379263762478) (lf 1433771) (lf 1433771)) (node (lf 131955422773448) (lf 9372026978707803340900) (lf 131955422773448) (lf 131955422773448)) (node (lf 8523817079) (lf 120958896029756) (lf 8523817079) (lf 8523817079)) (lf 12080701492)) (node (node (lf 33538930286629) (lf 9298239976024551850036) (lf 33538930286629) (lf 33538930286629)) (node (lf 17114587351) (lf 990876589812301836) (lf 17114587351) (lf 17114587351)) (lf 3383707) (lf 1035941173053407310)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638441930775) (lf 117653516222518) (lf 34638441930775) (lf 34638441930775)) (node (lf 107598382910851810972958756) (lf 127552744914956) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3211543)) (node (node (lf 5435957263) (lf 102258474139676) (lf 5435957263) (lf 5435957263)) (node (lf 55531042086981) (lf 139650460008506) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958115) (lf 107762072190996) (lf 1958115) (lf 1958115)) (lf 3375457)) (node (node (lf 11476983971) (lf 8855247898978539700270) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 1144052852273938516) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085498367650955440) (lf 96768163708966) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 6442680325)) (node (node (lf 1062946280492531852) (lf 102266661453876) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 65426780905495) (lf 1022431474957811738) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872496543863466033208) (lf 1802302) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 8926167094))) (node (node (node (lf 106501) (lf 16107233392) (lf 106501) (lf 106501)) (node (lf 11511308765289616048152) (lf 16107044918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 131407277777095) (lf 990883187016384526) (lf 131407277777095) (lf 131407277777095)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 112156629106716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127008023060679) (lf 1035940071327039564) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501005) (lf 990895282181341206) (lf 8389501005) (lf 8389501005)) (lf 3309929)) (node (node (lf 783718705347707014) (lf 9297996778346138517550) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 131405666967751) (lf 9372081014206750490710) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023651) (lf 990893084902883376) (lf 2023651) (lf 2023651)) (lf 927837189676056622)) (node (node (lf 1071953480082866318) (lf 98962489638964) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9076770979996205891734) (lf 972880880249536572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 127557308317776) (lf 2056379) (lf 2056379)) (lf 927843786880041018))) (node (node (node (lf 139269) (lf 1117018060839911524) (lf 139269) (lf 139269)) (node (lf 1548349) (lf 1144050653250650166) (lf 1548349) (lf 1548349)) (node (lf 108807456308923179341512744) (lf 1044913185855356942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391803)) (node (node (lf 117657878806662) (lf 139646433132572) (lf 117657878806662) (lf 117657878806662)) (node (lf 5973286981) (lf 117661569302606) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 990893083426488346) (lf 8523735143) (lf 8523735143)) (lf 3408249)) (node (node (lf 11342766245) (lf 1116988373153251374) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412305) (lf 138554572243056) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566549) (lf 846777889176649784) (lf 8389566549) (lf 8389566549)) (lf 1144009971924451374)) (node (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 14564376776) (lf 14496325720) (lf 14564376776) (lf 14564376776)) (lf 1720444884832075838) (lf 112159112200268))) (node (node (node (lf 11476770955) (lf 1144050653720461432) (lf 11476770955) (lf 11476770955)) (node (lf 69823216705583) (lf 1035930175722389562) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150634525732254580904) (lf 8560027921910960783380) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369)) (node (node (lf 33537050976269) (lf 1080989262411497500) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302231115) (lf 14362001492) (lf 5302231115) (lf 5302231115)) (node (lf 9372026984762097385646) (lf 7674674287159932289060) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408255)) (node (node (lf 11745452195) (lf 9371972905825460846638) (lf 11745452195) (lf 11745452195)) (node (lf 12470386349580669698066) (lf 9372063008604333998182) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 8523800679) (lf 999913479102660668) (lf 8523800679) (lf 8523800679)) (lf 1026919680013271092)) (node (node (lf 93091568025198314593337380) (lf 927843783054671926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 23623114840) (lf 999895883695128588) (lf 23623114840) (lf 23623114840)) (lf 3260681) (lf 1135020364117164037)))) (node (node (node (node (lf 1597573) (lf 117656804655190) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 131948912214070) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108474179749) (lf 81373390077966) (lf 128108474179749) (lf 128108474179749)) (lf 3326231)) (node (node (lf 1204243) (lf 131948911968284) (lf 1204243) (lf 1204243)) (node (lf 125907840344261) (lf 1144016568389992506) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 122060555845652) (lf 1859787) (lf 1859787)) (lf 3490145)) (node (node (lf 10773348921001831055364) (lf 95663149203502) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898132676) (lf 131955757547606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 846767993571999782) (lf 958515) (lf 958515)) (lf 126452897726492)) (node (node (lf 1433647) (lf 9371783757939645825076) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 936838889090973732) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 122060556238916) (lf 136905641107641) (lf 136905641107641)) (lf 125353251864630))) (node (node (node (lf 1155205) (lf 16912539772) (lf 1155205) (lf 1155205)) (node (lf 136351858458792) (lf 125351037239350) (lf 136351858458792) (lf 136351858458792)) (node (lf 135805189808295) (lf 990888684574605326) (lf 135805189808295) (lf 135805189808295)) (lf 3375413)) (node (node (lf 83417800140907063963435012) (lf 13825064988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023109831) (lf 138552156323916) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974509) (lf 999907978994302998) (lf 1974509) (lf 1974509)) (lf 3375473)) (node (node (lf 1035923583015338118) (lf 112161863598126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405666967695) (lf 16643981408) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 999902483180912688) (lf 2056403) (lf 2056403)) (lf 11678031918)) (node (node (lf 62125695688745) (lf 1144013269855010868) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287348821) (lf 12617474108) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436586065756220) (lf 127558248792168) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 102261024309253))) (node (node (node (lf 1106053) (lf 1144039658134208519) (lf 1106053) (lf 1106053)) (node (lf 68723570810909) (lf 918836585008037946) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904835916005) (lf 108861181181966) (lf 136904835916005) (lf 136904835916005)) (lf 3350935)) (node (node (lf 3825410069) (lf 1117010363385823260) (lf 3825410069) (lf 3825410069)) (node (lf 7047159881) (lf 9150548944137946316878) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 120956614328346) (lf 8523735087) (lf 8523735087)) (lf 3539321)) (node (node (lf 11879653541) (lf 8855401021365870575662) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 139654889193596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852433461) (lf 936849882932035640) (lf 7852433461) (lf 7852433461)) (lf 837768495663366196)) (node (node (lf 3691405347) (lf 1026919677798645812) (lf 3691405347) (lf 3691405347)) (node (lf 16644776136) (lf 2056412) (lf 16644776136) (lf 16644776136)) (lf 140204511772894) (lf 1080976069681348684))) (node (node (node (lf 7453250302387237781643) (lf 11677319196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548465) (lf 1144016568389894202) (lf 1548465) (lf 1548465)) (node (lf 893027) (lf 999895884231999508) (lf 893027) (lf 893027)) (lf 3391829)) (node (node (lf 1237135) (lf 1117019159478976540) (lf 1237135) (lf 1237135)) (node (lf 13893198019) (lf 15435874388) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992464) (lf 103365099356196) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539327)) (node (node (lf 11879669925) (lf 9372026949020989390894) (lf 11879669925) (lf 11879669925)) (node (lf 48933972369429) (lf 138003474382860) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 118759872987196) (lf 7986798647) (lf 7986798647)) (lf 1116991672560844852)) (node (node (lf 101716973740197) (lf 1026922976333217846) (lf 101716973740197) (lf 101716973740197)) (node (lf 843875) (lf 990895281510252556) (lf 843875) (lf 843875)) (lf 3162383) (lf 117653516222471)))) (node (node (node (node (lf 1597575) (lf 1117010364392734806) (lf 1597575) (lf 1597575)) (node (lf 93696104730988573316399126) (lf 1035945568885194806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8707908163813707907236) (lf 990876589946519566) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941)) (node (node (lf 5570256915) (lf 927843783054671900) (lf 5570256915) (lf 5570256915)) (node (lf 1026932878448541828) (lf 9298194943326812946490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1663147) (lf 6936723451720333836310) (lf 1663147) (lf 1663147)) (lf 3424613)) (node (node (lf 15369412773) (lf 1135002771930923054) (lf 15369412773) (lf 15369412773)) (node (lf 8707854107422429315212) (lf 1035945568885276758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 120957419634726) (lf 811059) (lf 811059)) (lf 139646903238684)) (node (node (lf 34637770743823) (lf 927840484922605620) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311441649815) (lf 16845684774) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521802424) (lf 999913479773749318) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 138546787041285))) (node (node (node (lf 122887) (lf 125353386082400) (lf 122887) (lf 122887)) (node (lf 94905178124558541550665770) (lf 139646433230902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870067985174806694) (lf 999900281875922958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567)) (node (node (lf 10000416900) (lf 1080977167783411740) (lf 10000416900) (lf 10000416900)) (node (lf 8486466157489772093574) (lf 9371972922318135263308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484301) (lf 122060555862038) (lf 16980484301) (lf 16980484301)) (lf 3482023)) (node (node (lf 3825541159) (lf 927837187193028654) (lf 3825541159) (lf 3825541159)) (node (lf 8781587041621250719886) (lf 136354743648356) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1728691) (lf 107763951239216) (lf 1728691) (lf 1728691)) (lf 1035923580733145134)) (node (node (lf 1369155862660448272) (lf 8486466143189543338036) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 66526963769429) (lf 15235317828) (lf 66526963769429) (lf 66526963769429)) (lf 139104664527069) (lf 1080966172666970117))) (node (node (node (lf 1646725) (lf 1135033558861054054) (lf 1646725) (lf 1646725)) (node (lf 12685107381) (lf 927843784262795322) (lf 12685107381) (lf 12685107381)) (node (lf 136905372803301) (lf 14765113358) (lf 136905372803301) (lf 136905372803301)) (lf 3293509)) (node (node (lf 32437539397643) (lf 16107044892) (lf 32437539397643) (lf 32437539397643)) (node (lf 15638012103) (lf 126457662455886) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 122060555894810) (lf 16175194319) (lf 16175194319)) (lf 3391869)) (node (node (lf 15637815465) (lf 131953073193006) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579145) (lf 1144046255204073568) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980549861) (lf 114361557975096) (lf 16980549861) (lf 16980549861)) (lf 98965106884660)) (node (node (lf 12550824083) (lf 8855464075059188760628) (lf 12550824083) (lf 12550824083)) (node (lf 16913244364) (lf 999877191997177868) (lf 16913244364) (lf 16913244364)) (lf 3195139) (lf 113258758045774))) (node (node (node (lf 9961448974183116652550) (lf 1144009971319816220) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4765294659) (lf 9150548933142830039098) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 999900282278576148) (lf 909355) (lf 909355)) (lf 3359063)) (node (node (lf 14966546575) (lf 1144046255204073500) (lf 14966546575) (lf 14966546575)) (node (lf 12248998395249496195084) (lf 17046683732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312604388730732592) (lf 990906278237306916) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 98959536390149)) (node (node (lf 12685025445) (lf 927840484519755828) (lf 12685025445) (lf 12685025445)) (node (lf 12544308436063486623812) (lf 16845488142) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130775) (lf 14899707964) (lf 16712130775) (lf 16712130775)) (lf 1144013270325116980)) (node (node (lf 134702591025317) (lf 1144016568389681206) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892579) (lf 990899679556829196) (lf 1892579) (lf 1892579)) (lf 3293455) (lf 125353386082388))))) (node (node (node (node (node (lf 548875) (lf 136348368306260) (lf 548875) (lf 548875)) (node (lf 9002857884217955877012) (lf 113256140750902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 57731139018789) (lf 1044956069225103372) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 927837190347636870) (lf 1080962874132037660) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 13624729795) (lf 131953878499386) (lf 13624729795) (lf 13624729795)) (node (lf 2056429) (lf 882786895388983316) (lf 2056429) (lf 2056429)) (lf 3211609)) (node (node (lf 11208532131) (lf 810743596075876398) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 1135033558256894036) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919587504) (lf 127554355527716) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 113258757996572)) (node (node (lf 15906349197) (lf 1144013269854765108) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 138003474464790) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 13959299134) (lf 66527500640313) (lf 66527500640313)) (lf 102263641554998))) (node (node (node (lf 1597587) (lf 15436128358) (lf 1597587) (lf 1597587)) (node (lf 11511025036863824265240) (lf 786486) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214782563847118798918) (lf 8560027918612425900046) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 12013723795) (lf 1135009369000722460) (lf 12013723795) (lf 12013723795)) (node (lf 98531217785703672605851654) (lf 7896134317226884448332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194637) (lf 7674674279463350894614) (lf 7584194637) (lf 7584194637)) (lf 3424615)) (node (node (lf 88859811084653856798556166) (lf 837765194645454894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 9372026971011221946454) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007251) (lf 14765309990) (lf 2007251) (lf 2007251)) (lf 837765197128482862)) (node (node (lf 792729753094504590) (lf 9371873829932193398836) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9076798002144061571270) (lf 138003474743352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 999917878491414608) (lf 1007675) (lf 1007675)) (lf 918836583665713157))) (node (node (node (lf 1237127) (lf 139647037456480) (lf 1237127) (lf 1237127)) (node (lf 1126003273486385306) (lf 1135039055815114806) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 66528037642343) (lf 8560136005003482988558) (lf 66528037642343) (lf 66528037642343)) (lf 3277113)) (node (node (lf 10256777027746147745798) (lf 6443139100) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5973286983) (lf 113256140800078) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 990888685379911706) (lf 8523751535) (lf 8523751535)) (lf 3539315)) (node (node (lf 3825606697) (lf 1026916379263664174) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412365) (lf 138553901154406) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131093) (lf 14765391920) (lf 8121131093) (lf 8121131093)) (lf 1135002772535476270)) (node (node (lf 16174686377) (lf 12080382004) (lf 16174686377) (lf 16174686377)) (node (lf 103972048106303450790821912) (lf 120960775381080) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1720444884832141422) (lf 1135009369739460666))) (node (node (node (lf 1812062219) (lf 1144046255673950320) (lf 1812062219) (lf 1812062219)) (node (lf 2072765) (lf 12482936890) (lf 2072765) (lf 2072765)) (node (lf 9150666052579048063176) (lf 7231862348601457147924) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342663)) (node (node (lf 15944730714125) (lf 131948912312348) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077641) (lf 9298194954321929224270) (lf 15638077641) (lf 15638077641)) (node (lf 17114718415) (lf 990888686051000356) (lf 17114718415) (lf 17114718415)) (lf 3539325)) (node (node (lf 1400995) (lf 1035923578652721198) (lf 1400995) (lf 1400995)) (node (lf 131955422757064) (lf 9372063007504822370404) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121147495) (lf 12616974396) (lf 8121147495) (lf 8121147495)) (lf 98962489376773)) (node (node (lf 33538930286613) (lf 9372026952319524274228) (lf 33538930286613) (lf 33538930286613)) (node (lf 17114587343) (lf 990882087370522636) (lf 17114587343) (lf 17114587343)) (lf 3178761) (lf 1080977169192976462)))) (node (node (node (node (lf 1138821) (lf 139646903238740) (lf 1138821) (lf 1138821)) (node (lf 31339772698647) (lf 688182) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598678058756990325784612) (lf 990873291411587086) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227927)) (node (node (lf 3288473613) (lf 113254932594716) (lf 3288473613) (lf 3288473613)) (node (lf 97926090784102505085681668) (lf 1026922976333529146) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056431) (lf 990906277163565076) (lf 2056431) (lf 2056431)) (lf 3408225)) (node (node (lf 12013854883) (lf 9297969756748374245422) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 14362083414) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085497268139327664) (lf 6936804525309719674918) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 125351036682245)) (node (node (lf 1062952877965000844) (lf 837768493180338228) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12618104419557713788998) (lf 1022435873004388378) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643491687329514818043960) (lf 1818686) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 1089590))) (node (node (node (lf 172037) (lf 16644087928) (lf 172037) (lf 172037)) (node (lf 12416622761) (lf 16643981366) (lf 12416622761) (lf 12416622761)) (node (lf 131407277777063) (lf 999890386271125518) (lf 131407277777063) (lf 131407277777063)) (lf 3244337)) (node (node (lf 1220629) (lf 1080976068271767580) (lf 1220629) (lf 1220629)) (node (lf 118211393151171) (lf 1135019264605585484) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175177957) (lf 103364159832086) (lf 16175177957) (lf 16175177957)) (lf 3359083)) (node (node (lf 8486285992611741450374) (lf 9371783754641110941742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 15301640288) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 999900284157624368) (lf 2023635) (lf 2023635)) (lf 95666437783598)) (node (node (lf 1071953480082833550) (lf 1080962874132299828) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076798002144061472918) (lf 138003474776124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 122060556402776) (lf 2072701) (lf 2072701)) (lf 102263507550266))) (node (node (node (lf 335889) (lf 1135032458745249797) (lf 335889) (lf 335889)) (node (lf 33539064504349) (lf 1144052852273938486) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807751488355205487591464) (lf 9529966606) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440955)) (node (node (lf 1677910037) (lf 14362001436) (lf 1677910037) (lf 1677910037)) (node (lf 7047028805) (lf 8412679181188222074958) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 101165404979226) (lf 7449927759) (lf 7449927759)) (lf 3424633)) (node (node (lf 11879653543) (lf 1135002771931168814) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 139654083887216) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566517) (lf 7674692312553558081592) (lf 8389566517) (lf 8389566517)) (lf 98959670804485)) (node (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (node (lf 16644776150) (lf 15235481688) (lf 16644776150) (lf 16644776150)) (lf 14093884496544902529086) (lf 112159246516300))) (node (node (node (lf 13624254603) (lf 1144052852743716988) (lf 13624254603) (lf 13624254603)) (node (lf 69823216672815) (lf 1080966172667183162) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150666052579047833768) (lf 90169885884436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342673)) (node (node (lf 1269911) (lf 1117018059967332380) (lf 1269911) (lf 1269911)) (node (lf 13893214411) (lf 1144031961552699476) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 990893084097576996) (lf 1974385) (lf 1974385)) (lf 3441023)) (node (node (lf 12550791339) (lf 8855473078959908634670) (lf 12550791339) (lf 12550791339)) (node (lf 14430134467) (lf 9372081023002843512934) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 114361826410556) (lf 8523800663) (lf 8523800663)) (lf 1026919677798285319)) (node (node (lf 93091568025198314593337364) (lf 102260219002934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 23623114832) (lf 96766418878476) (lf 23623114832) (lf 23623114832)) (lf 3293449) (lf 1135020364721520718)))) (node (node (node (node (lf 1138823) (lf 1026938369496236039) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855654) (lf 139646433132598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705543946405) (lf 6124994650483552600078) (lf 134705543946405) (lf 134705543946405)) (lf 3162395)) (node (node (lf 1543675923) (lf 136347495350300) (lf 1543675923) (lf 1543675923)) (node (lf 918844288368394372) (lf 9150611983537613340730) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859755) (lf 14765162516) (lf 1859755) (lf 1859755)) (lf 3514795)) (node (node (lf 12148056227) (lf 95663954509870) (lf 12148056227) (lf 12148056227)) (node (lf 8117504253868195217548) (lf 136353804124246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 103365233573926) (lf 974947) (lf 974947)) (lf 131950321729564)) (node (node (lf 34637904994343) (lf 918833285667848244) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110881991) (lf 936838890701586468) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904835801273) (lf 14765555780) (lf 136904835801273) (lf 136904835801273)) (lf 126452763508790))) (node (node (node (lf 1220741) (lf 17046741118) (lf 1220741) (lf 1220741)) (node (lf 1531963) (lf 126450683084854) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394310) (lf 999895883829346318) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391797)) (node (node (lf 83418980732527781374738436) (lf 113256140750876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7896134315035445444742) (lf 139651667968076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 108861718052886) (lf 16980484325) (lf 16980484325)) (lf 3408241)) (node (node (lf 1384489) (lf 918829987938271278) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 16912449632) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056371) (lf 103365904662576) (lf 2056371) (lf 2056371)) (lf 11678048302)) (node (node (lf 62125695688721) (lf 117659824472116) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526426882133) (lf 16845865020) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436586065690684) (lf 1818844) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 1026922976333217797))) (node (node (node (lf 1384583) (lf 1144039658738401380) (lf 1384583) (lf 1384583)) (node (lf 12685107381) (lf 927843783457488954) (lf 12685107381) (lf 12685107381)) (node (lf 136905372803303) (lf 999917874062229518) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 5972893717) (lf 1144031961552699420) (lf 5972893717) (lf 5972893717)) (node (lf 13490512069) (lf 9371909873022863589454) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 10335272986) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 12416524453) (lf 9150548926545760272430) (lf 12416524453) (lf 12416524453)) (node (lf 101553901283135817486237712) (lf 1080989262411497568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980582645) (lf 12348538936) (lf 16980582645) (lf 16980582645)) (lf 918833285130780677)) (node (node (lf 12550840499) (lf 1080962874132398132) (lf 12550840499) (lf 12550840499)) (node (lf 16913244364) (lf 1859806) (lf 16913244364) (lf 16913244364)) (lf 140204511707358) (lf 1135019264605519877))) (node (node (node (lf 81000833945388945089052676) (lf 95663954444316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 117660227125306) (lf 1515697) (lf 1515697)) (node (lf 893003) (lf 96766955749396) (lf 893003) (lf 893003)) (lf 3424597)) (node (node (lf 1826967) (lf 1144040757645852700) (lf 1826967) (lf 1826967)) (node (lf 13893197963) (lf 16107044948) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992432) (lf 936838887815757860) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8925708295)) (node (node (lf 11879669901) (lf 9298276001523035996206) (lf 11879669901) (lf 11879669901)) (node (lf 46734814781461) (lf 124809469067276) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 1044956072446328892) (lf 7986667575) (lf 7986667575)) (lf 1116991671687872519)) (node (node (lf 101716973740181) (lf 1080966172666970166) (lf 101716973740181) (lf 101716973740181)) (node (lf 811075) (lf 103363488743436) (lf 811075) (lf 811075)) (lf 3211535) (lf 6443139079)))) (node (node (node (node (lf 1204363) (lf 1135024762163740677) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 1080981565829988406) (lf 1515577) (lf 1515577)) (node (lf 9003056068993060733092) (lf 999883789201260558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861)) (node (node (lf 10134659219) (lf 12482723868) (lf 10134659219) (lf 10134659219)) (node (lf 1026932878649892996) (lf 9298239979323086733370) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9224444023323630321834) (lf 7674593214670058078230) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381)) (node (node (lf 8412526037914533249156) (lf 1144009971319881774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898083468) (lf 1080981565830070358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 11140579366) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139647037456412)) (node (node (lf 34637770711055) (lf 113261777895476) (lf 34637770711055) (lf 34637770711055)) (node (lf 118211661586583) (lf 124809335144496) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531562716496056) (lf 114362497499206) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 138547391594550))) (node (node (node (lf 188423) (lf 126452897726560) (lf 188423) (lf 188423)) (node (lf 94905178115550791936065562) (lf 1144039658134208566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1908841) (lf 8560117990604973473806) (lf 1908841) (lf 1908841)) (lf 3473719)) (node (node (lf 98966046916740) (lf 1117005965339246620) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466157489704943750) (lf 9372026965513663807564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072813) (lf 14765178902) (lf 2072813) (lf 2072813)) (lf 3359091)) (node (node (lf 7046766631) (lf 9150512897748741242926) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297806) (lf 138553766936676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056518695862450) (lf 108863462883376) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035923580867362862)) (node (node (lf 1450159) (lf 8855401024664405458996) (lf 1450159) (lf 1450159)) (node (lf 66526426865737) (lf 1044959921408114758) (lf 66526426865737) (lf 66526426865737)) (lf 1139548161054703804) (lf 1080966174076698682))) (node (node (node (lf 1646761) (lf 1135033558995271782) (lf 1646761) (lf 1646761)) (node (lf 139100906021045) (lf 9150512904345811009594) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835899593) (lf 14899331086) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)) (node (node (lf 10404224881745549475850) (lf 16643981340) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14027399365) (lf 131955220676686) (lf 14027399365) (lf 14027399365)) (node (lf 16175194287) (lf 14765211674) (lf 16175194287) (lf 16175194287)) (lf 3416479)) (node (node (lf 15637881001) (lf 136351119769646) (lf 15637881001) (lf 15637881001)) (node (lf 114912791199944) (lf 1144050653250650208) (lf 114912791199944) (lf 114912791199944)) (node (lf 16980549813) (lf 122060556140600) (lf 16980549813) (lf 16980549813)) (lf 963869285229969460)) (node (node (lf 837768498751226002) (lf 9371972909123995729972) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16913244364) (lf 78074720927756) (lf 16913244364) (lf 16913244364)) (lf 3260675) (lf 963883579015348302))) (node (node (node (lf 9961593089371192508422) (lf 98959670804508) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 5570601027) (lf 9298122885732774887482) (lf 5570601027) (lf 5570601027)) (node (lf 811051) (lf 101165002326036) (lf 811051) (lf 811051)) (lf 3408215)) (node (node (lf 14966513807) (lf 1135043453861691420) (lf 14966513807) (lf 14966513807)) (node (lf 12249124496039062568972) (lf 131948912312404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507191877809) (lf 118758262374436) (lf 132507191877809) (lf 132507191877809)) (lf 3624108037)) (node (node (lf 11879620749) (lf 12080037940) (lf 11879620749) (lf 11879620749)) (node (lf 12544182333624451366932) (lf 120956211978260) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783975) (lf 127555966140476) (lf 17114783975) (lf 17114783975)) (lf 1144013269854748679)) (node (node (lf 6936804533563976614036) (lf 13690830902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1859779) (lf 990900779068473356) (lf 1859779) (lf 1859779)) (lf 3326223) (lf 126452763508820))))))
set_option maxRecDepth 524288 in
private def p21689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a4c02a46a984da09a43d2464b87ea13442ba8eae80ab140c4198ea7007614ac7568ea100aa1c843b687550efa12a42a581630c95015628188331d5a0152325c26d1d5101567508ea70b4600ec29580550e761ee442981c9178209b426a8e9b087e3724424865107ea15b435e86a90852048c3ca40558a9e3a84753803500aa004c01c805b0952192c0968e9d0f761c9c3a5873d0392063413584cd02c238823ddcea70f7609a413787c88f77015402d8013025a3a74753803500721eea325c64b0e451b7673386dc8c973a84753864b0f0609b43d2464b8952153c7508ea7006a00e432584d5039206340b08e211d4e1e0a3ddc64b039206340b084d50952153c71087ba9d5f048c21447bb9c921eea756c03500720934755c1c903253aa626a8e218b4638821cac527072a1672325c03b0a56192c4294ea7807200d475146298c520682752c54b095216ce2d185b29d3b0ff474e4ea3839205a40c64ea18af22f4274fccf5190a07a46a945b58b4616d26e4c1631b913a7622b857b17393a6e22b8e9989b2141a710c5b30dd33884374466b8d7a19aa325c4a90a9e168c3e4874b02c6074411e85b98b72192a0efc1df0a7d3a5e2d3816304d208f274ac035007207040b2818c9d2708c4741c263014939fe059871a97a3136c2e94bc1806a00e4283849303192eae26d8e80973b136421c473389be070c283452b87f6156422e84188a0714ac01a80391d06126c399850303191a7e35e869e8e67123c3994b898d9217ac029466d8cda014a295c48f0a561cce0e4850a8d831a7436886e08d0b1a14305c6d70c151a1e36f86c10a3d14ae7418e7f0a56148c5d5859d0a0637c45e88ba50a6a14ac24d848f008e0114024804b17122df45ce81ab17820eb40cc838b0e6518ce34386038db2180a2fec6330d1617f25d5c5970a061194030848f008a126c02481ab008e2eac5d28b8916fa2e7410781990e493a4604b80c69d1f09bc4964e8593f63a14527498583a2074c4c2463d8da218f2746c5530d871b44361851e8c6f1b7c31b45f58dae17d2745ce6b0ca13a261348a4e8be71b642f94e8784d63a16136891c9d07123c740c1c90a0d39fe295848f0a46118c28282e50b3120f63398380907720ec41e80608cdb17ac364866c9cfb09c42834e7b808a06c230ec6c90c39215e429885700c1072e0e580609cf3070426f81ac9bef16ac6fb4e778b5615fc27085d28d2b169c13586949cbb39742e946818da21a0273ac15b00c139ce32b86529ce306fc0d44e6f837e06b2736c63f1cd71af43544e238b4e09ac71146e98dd2192c2e4c5a50b92146c11e4e699bd21b6a121c5ad0485399e36f868e9c3f0fd470f4e658ada13342e34de58546109a121cde5048516fe25885be9cc70d6419e4de185c601822e0c5ad0b82170c2948de08c2f1b5c30b45ed8bda014a322c6c90c89192634586488baf16b42eb4e61886211b272fc4b30a09397629882429cb7131c2e346b189be142a240c6b1090117462c085d08bc3178436e4e59869213e272bc16f093d17362d285cc9cab134c2e64e5389b6175a34ac5710b95178e2f186949c6f131c71b4e5187ba36da727c5ad0bb1092e2d6824a875f09bc72443a9875e14bc1d44e4d89aa16942b8826f0b91392e0918d1c85ef137424f42f585ee0bd40154e498b4a16c47138e478b4a15b426685c888570fd42154e4585de38422ddc54d0b75390e0a9814d08351abe1fe8401025d17962f286af09010bce24086db0dd61aba178c2f305e200aa720c1691c7f16b41214e3d897e062a353c6a70ddd38ee1ff8401005538e62b785c69c6f15c42e34e3589ee38ce36e86df0d6d38c66de86b49c2313047084e2f898e38b62d285c89c57043c09a4e2987f612ec7084e279c421ba2314c6290d4f1b443534e2584ce37ca70fc2a30855173e2e78e1f0341388e0e9823c8b8f16942e34e218dd61b6a315c6bd0c55387e31586bd0de1387609684e50261386e024812d09ca37fa2f6c6b30bd910be14082b88413012421781a5025d07fe01c814d020e047a052c1ff0a520822051c0a5014614fa70cc1d70485385e01b855b0185385601b80609c1310c416e8e089c27012c14382ef056d11a60a7814d03150cde19b84689c2316b40b4849e9c1f138c177849e9c1301247044e0d809205440304e0b828e089a05dc0a10175382609880290575381e16c832b06c9381602582dd00c1380e03c84c10315380613b8d3a8c371b6430d4dfd809237f26ffc14d0092041c0984dfd8262004c0304dfb8092053c09946618dae19826fcc5ab0af237da2dcc5e50db616e26fbc4e90ba537d60b48191049201ac03c4df38b5212dc2ae85be9be308cc0304def85ce01826f6cded0b721b6c2f2864b0d7e08f423f851e9bdb11d423c851f047a1b0c368864e8183027c0604deb86d60ed41c74de98dd6192a120c5a503a615c41208dcb0b91379e6e983ea9bcb14a42df4de38b5a05a412c82469bc3122c1214ddf897a0f626eec1d7040d376e1da83ea9bb30fec20c4dd78c1e1b242fc4dd585c216626e9cdbd0d1937462ab8dcf8b5212fc2df4dcd8b4a172c2e6851108e616ca6e5c6ed0c9b1b7c3264dc983a208f26e3c5a90b7d37161a383ea9b870b8c2374dc18b56175a6dfc28105ae156414d4dbd8dd61ba2234c287057d119e233805f08d1) (ReplayFast.packedGroup 6 0x13542e74f578222102a7aac4e30b060ad421b4f5384a21aca7a8c2591c813d3e2a685b49e9b157c6e346bb84b63c3c35d8dc69e97157c1328dc69e9305940d642f585ea127a761c5611d853d1e2d88e270b953d160c8831108413d0e33a86ec86df0dbc1244f0d8baa37042988f0c9e8312e42b08dd88877156421d4f3f8cea19fa79ec5790ba93cee1dd858c92df13544b74f398af63cca79bc57d1e653b662a78ed89e6b15e4799c55b04621672798c4931df53cbe08e841a9e5b1a9c3254f2b8b0610e2736c1230c9639b410b4f2987ea15d43614f2783ae0912792c173048d3c8e21f84389e4305bc77d4f1f84aa3c762a785b49e3717bc36d4f1980be0f5278bc1231a3d3c5624e818e9e273c4c4f2824f153d3c4e12a825313213c460a881328d77120c24586ba9e1f148429485d31e1b124c71f4f0b823a3c2625d84209e0f13ac24f4f058ade0ed42e5866d9ba60fb21abc66d06ad3c0e37685e10b613c06254854b0b613bfe0b48efa822f045c0c5443b8af610ea77ecee707d93bee12b8e189df311542cc4ef7850a0a5a77ac57f1de713842ec4ef18462166a773c68f0d1a17846de85b108e6171a33cc2a1071d19962a8836b06fa19e4339869f0cca10241c78e43887e0a8421b443b88aa10dc21d848309ca390c773812c9ddf389c2d94eed89ca10da775c0b304aa0e0c2d98ee98cf61b92773c10708353b9614082b69dc73aac1a38ee19bea1b9276fc2db05d210da76ec15302593b6e1bc8c989db309542d94ed78a9a3aaa76ac28f0cbe014a769c6bd0b123b4633e86ca8833117c20c429589720a546ec4ebd896e3af26f6c5571bda0ba42ce4ecf8bc21b32766c5450886162a765c15f08dd3b2625f8eb89d8f06b40d7816d02613b1622186df89561b7a761c11d04013b062ee85f69d7f182c2ef4ebd8aba376275dc165093d3ae61338dc69d5712b42d84ea38b0237da748c25b1be5397625e8dc68ba3139c2e84e03877636ca6fac5e307d537b62ab859a9bcb05742354dc98a8e0ef42c446eb812617aa36fc28d08111b661dd85888daf15e427385d88677124419d46d1838a0182367c28105751b261db85888b9f16942e746c78b5a37d2362c5a31bd91afe01a8e0288330fec20c46bd8ae6379235dc5ab1cb909061358240864f0fd419343958a5e0e52359c5a71b911ab601f8e908d4712d4755469b896a3a8a204c3f3081102d601780b4884f0fd4213411580620452089c03102250a460198290851f00cc147429380660a4a03bc02d00ed032601f80c8818f00fc06340cb807e032a062c03f018902e601780b880fb00f403e407f807a01fa041c03d0105020601e8080824f0104093412580820492094c041025102de01780b6854f010c15342a980860aa2152c0430549172e2d285ca88530fd421446758dbe19d234bc6df0d3517be37585ee8cfb1bac35146658dd619f2006c6b30019189635986248c631acc31845fb8d6617ea32bc6b30cc9188e36486228c1f1b2430746058d92181231dc6570c751a0e34b86828cf71a5c33d46698d2e19a2240c6bd09011a7635e86ba8d171b4436746398da218e233bc6d10ced1956368869c86db19541b6465f8caa197a344c6550d1119be32a866e8ccf195433346718d161ab2313c68b0c4d187e345861e8bbb1b642ee465b8db2196a2edc6d70bb5188636b86208a3f1b1c28f45f18d8a147a2f7c6bf0a3d0db6338836c80a717c402945e98bde014a2f3c5e900a5177e2f38052801b177c00645dd8bba0032329c6530cae1bd47164e558b4a395211ec5a7047908fe2d3823e8b63168c2d845b78b4616da205c3f30815103e1f9840e881b0fcc206441187e61042143c04b050d0a261ff82889d4316ac7504bd18b562f425cec3fd1739399e1ac8e668f7712cc3dd4eb782ca39e2729c5ab1ca516fe2d485be8baf13a42eb45d18b561742715c0491c5508260a782089c37053470d4e1d80923872721c3fb1c8510be025842e9d6b134c71c4e198b5a386219bc04b066d38260a98e08817700dc05d412d809204b2097c049025d04c60248130826b012409a42bb80960aea15fc04b057d0ae602582b8856f012c15b42bd80960af22eac5ab0ba9174e2d585d28bb316ac2ec4133809204ca03cc03500f102f601b80bc810f0114043443d87fa10f2060c0370181033602380cc817f00dc05f40c3806e030a20dc3fb0835107e1fd841e88770ff421d443987fa10e221bc3fd086d047e01c811e853300ec14c429780760a5a14ec03b05390a6e01d829a853f00ec14f42458b5a0912123c5ad048d09262d68248883b0fec20e442187f610822e2c5a90b89170e2d485c29bab168c6ea452b895e14aa74ac4b51d291abe02486ae9b7f00ec6df45db8bb600322f5c0530bd61b2431781bc9d6734ac2798d229d63048c2238d2a9d5f352c6a185871a6101d629f80ad00e90dbe24b817302e214fc1b78371005501d624b849500ea38ea193c4cd08510a1e193828705713aa6292852d0b313a9e0228049035537562d38a8a9b6b156422e85989b2b313c0cc8d1e9a0336d468084071b2910662ac8dd5083116862be83ab0a4e16722cfc59f0a421682144c2db05c20a22733c4dd05de0cfa5eecc1f1822039c5ee47bb89ba0d64285435b89ba118c1ad850480ab3a5402a45b98b4616e202ac0370072)) (q (ReplayFast.packedGroup 6 0x402a81ec063011201fa81dc45d095e141a6e0c06900f1139e2738dc0a0730b941e9503780d61afa81ac01100320182819c00f002e0182051c0a3017940c6172835e85070a0c14c442b8d0e1a942154e17817e385c051502f8afa15ec15d502d808609f476a41f583ea047a815c06d00de127a814c41505313e3e1718f8ea04f067c03e5025864601fa811c19900f93e060178f80866b00d4030432986520cd424f4663858609f4152828f0cb6198a2e8c5430b650f861f085d0a0430e2c0635005827a401280fc5e90c92089a80ec03101a600fc16a8f60a0373d9405b501986ca0d7c259831ca02f00cc16685eca02b019c03e50138abe157408f4eb9897e149475c501180f23982807c11f0315398624b81911cc2063a05ac1e701aa02d2806c0cf2017025c06250058416089a7c0c5ed0c0e02da797c039006a0642730c3fb08023e02718c24f14dd027e04f80bc98430c3403c4bcf802e01e25bec069010d1fd616d87f491f31bdc5ec48eb894638c237bc3fb07fa1bda404c0c70d0a0f1237bc6f71012111c22488ea91eb02242f648f38bea01f2477c01f00f1206e03c801f017d204e5ec8bcf0b0e2ea2404c3fb07fa23cc22188ec8ff70fec2008159023d1fde1fd83ff05351fd61fe83ff072e0aea3bbc3070edf0b7c14c46f9838e057c28346f787f60ff447788f9088223d229fc2df06160d9a21ac157023d10ce26385651c59105e2b08f2e83ef0b740fb40a7807e029c60d43d18906122c0d643a583d20e8e05f8c14873f12ec6ec41fd873a0b6c1e841f782a63982066c2810535029e0218c550746029c0208c33008631547048c6103ee31640fe805f05ae03346288025013e04c460a839f06f220243fa83bb0fed07f60fb8c59008631540208c331c12318406680a7008631540138025013e0aec60a839f074a158414d8c5106f220243fd8587080e31040fe8c28874b029c0208c331f4a31042c388090eee0de40f48c511852105c14d439f808631540208c33086614842ad8dbf0ab240146288c2906f2101c3fd41f7808631540208c331c12318405382db019a0f4404f855b1b7e16542ac8c1518a231040ff8c2903d2101c3b740a7808230cc0218c5516fa2dec0fb839d05b6033401380a7086a0aea0fbc04318aa0e8c0208c3303ee05440a9859f1882316463085871012206c1da881283ef2dec5be804318aa010461983a5188207dc0668025014e10d409841f7808230cc0218c5516fa2dec1cf810f026203bc80382ad18423e9413981f71c1a312460a80e90ded0e960208c33008631545be8b7b074a04c4012810f073e03321d2cc59008230cc0218c55008e2df45bd8431086a401c63080a70b0e033437c82ad00c10e7e1cf83a50a7d0e8e1d18c5e90830544098481398b20104619804318aa204c3fb83b71082401c3678c5106f23054804c09f0199401e21884350b31401608f81ff02b210e2801c1db02e238fa800c43d1dba10da498c34f069624c27ffc4c103213f162a28fc49ffb15e42e94ffb877a374e2b28dd307d9140628084ff093d3fe6023804502013fde2b88e2c9feb136422b85049e9b097c7a6450f9dde171a121c1690485143628784830a191af61fa86bc9fe72f447f8c5311ea13fbe2b483bb1fdb16c47f5cecf0b113b4e26483f5088e3b4a7f4c67d0db53f9e371869d09e93f9615a8583074d3b6e22485889c1f0ff47074d999b323b6c6d94fe389ce174a31bc6370d993f8613384bf0b853f7e716847d04790dd631c868b0d8607bc1ba858c9fbb162c7edc68b0d713f662c184369faf19a435041e383c617ba7eac4bd1e9538c62638565089238c47164fd380f206427e8c53104013f3e25285b69f833f043784fcd8a6209227e5c11d0976062a7e4cf7f0ddd3f1e224840b0d2e162a7e2c44908111a5e34b86cc9eaf1a7c7ab4fc384a616da7e0c69d09ed3efe25285b09f7b153c12885b29ba7374c2e34fbb894a3ee62a785b09f6f0bbc7dac4c106293ece1a783ea9e5f12ec7974fb184d62452718ce3109e93ebe2a685b081530334053c0a9014e14fa7d6c2ef09d6197a2ffc6670bfd3eae09584e503513ea61bc831f812e02e218bc48309220c62189c31f09120c5a182c313060a127a7d3c2c304fa02dc304828e9f4b054411a4413805a02442ef430988260c2414c4fa38916127418d4fa1804a00840724f9f8cce18521a0c37904fa0a3a19dc33b06813e7618683669f37031400481249f330b7415e4f978906124418d465f89823aea304c65f0c1136ee2798dba9c6b129471a4f95891212740c5430386060c3c24f4f93828600c401f80d10bd93e4619780868c0b18142fc4f8f882a0a6a7c6c097016d05360a6812c9f170e1c1e64f89814202f27c3c597046917de031807f00ee17ce2f985f68b9302d47b280c68a3b36f46f485c88a2f145c28e8f859c5a372e6e5823c9f0701b403c4f8182aa047a71ace350b61378601d8de09eff1a2c2c54f7d88e638b27bdc5ef0d953de636084088a37146c11e4f7780ce01fa7bacecf0b693bae2a78eea8d9f0b5c3674f738d161bba7b8c10502253dbe2e68f6d9ba60fba7b5ce270b6d3da61da80b31ecf0dac1c04f658c0618326efcddf1b8d3d8e26a8e2c9ec305142f64f5f82de37dc298824a9ebb150c2da4f5b848a091c29884930ba53d662b28f468b9f) (q (ReplayFast.packedGroup 6 0x12bc87e50af85ce0d7a7a6c4c720d11a0e0b28fca8be31374285438f9cee15ac2a38b331662414472983f5161e0dac1db85f10d060f9c1c782a315b138662a38449215d097e12f8e1909163d32762c5471d8944560a98132a227084c3615111888e109a887c5651cb538e62638e38a21b07243dd407180e20392865c54706d6432a885c3fd08ce2f62860c36b218144260358078a20f07440f950bf8bde19cc36590be8d63070c358483d8ad220f2882c1d10aca3e1613684d502c63e1241ec54706d60edc2f7883ca20711241f985650b4a151c37886ef0d3e1a2c85786c2a20312740d650ff8962170a87ec4530a0d179626b82ed0bc943ee0e181a6a1f3124c0c750f7896a06327becf7d0b6143d625a818ea1e709b47b150f183a23962721c2530b691b262b483b706d61a04345838f1c861b2283cc25120f143be2a38c7b21562c72876cb3308522cc2875c079031143a66ba8d7f0b0e354a873c5fb00f9439601c8037040d0ad615a9000a137059425a81c12135147e2d2851ea1c71b6c6de8432a1c3193c870451f88f6147c3618e7321c31bbc7ef447b88fe11ea86fc3db1b1941e683c86b29caf137c72b50dd9aea35a41bc8c84a10f137c84350db85c20f5286cc2dd0751435e29383b0a1ab02cc727c0c3192d17561f285d486b316041f28e4e84bb12cc1ac825ca1a715fc5ce50d186b20bbc18c429f85be0a7a55cc5b11e0212b455c50cf9e022a3a75fcebf018d43362708436a19715a47bd86c89d7712fc75c8ebaa1931a7434950c7807600e421050c5851619dc1be50c38ad627f2860c3b7217f1b24859d0b306f942f621f8508a17716d485cc63b0dcd1b160e9854d0d8939662a685a306d63962362c36b0d8942de20b8a9aa16b02cc3be50b3887e0a2c6ec50b18af610da362c5770d8942be2c4837311e510f6024804b087942b6856873a8c4b0494312861086eb15ac0e78374952f10fc20b8a968853131422385670851429634f90a4a15b12ec20e4383805e00cc1c150ab888e159c2c54e5987ea39620efc0270052077a854c4d920cd429e1be867b8cf617c2364c5470d9131ee2a38c7aa14b0a3447946c98ad21b227e9c34909e93c8e08e82ff00463f4a72cc5730d85369e315869d034213dc0908f22887313842bf843886eb151c1ba429785c20a5a18dc039006a062217fcee5082e0b8c14b425d85de0c6a124c2ed05fd075e0b481d704ba0922663c4c91cb131ce0918da697d731cc66380e717d53f1e2518fc6a14740ac03c50a18906124418a466f8af610e21aac0530cde0d5284fc55908aa10ec20d841f05ae0a0425c8296999b240446b8c7b8ad20edc2c64bf198f633340738bf08567012c159802aa13b11045b7467d8cfa1ad25b1c44716c5426e0c78dc11e91369e2b384c5088e10a4768858a8857151c6d343938aee0fd4151842b0be208543418392a13305bc12550978abe3b227abc4490a8a128c7e0843303661bc47ab818aa12b0724849c4b50a1518fe0b181d30246085c0d0862b0c7d3f462908fd0822f059c08b50918952152c205508f896a05a40c54fc988923f242194629824618a4838508d82be11c27e0c4c7094610cc2248fc0a117110c325508989be05940e084b5035207fc0c5508782ca12d424f50858aa611248355083890614842e94fdd9fba13da840c02102ce3f4a121c4bf048541fe224907d84de41ac7b984329ddf3bbc716507b9f7a39a47a950718882192a835c2210ad6162a215c3f508550dbe2d6836ea0d3129483d4f4589723d121e3c5291ea1035e06b83c6a05b0b0c8164ed38ae63b4a329c5710ca5418e06c9070a0470b548344da18aca3682808c0672045145e242901088f711ec28b4ff7898e3fda7bbc15b1eed18ce0468632a043034c81046f9896a1be22fbc0890bed0d0616383409f53034c7d44ecd8ace3b32779c57f1de541360ac906a86130b9c184502985ba418a0fac15703e93e1e0af8f869f8b0b8c8144f7182a64132730c1391ee123ce2518fc48d7b121473046ad899e1af2193c56d064d18b606786ac8377022c0dd88f30c59029e01e80a6819b0b5c0664f0b85c21fda772c5611e15140e16b8ee4850f0b641434487890e140a70dc1071c3510be16b842e8ca709ac3298e22a0f73c0c7fb50799ce61b9c2da507788e611e47c24ef387ca3bca83ac2e907a941ce16880930bbd0af616c832b057941c62c3822aa0df156420d506d89d60cf2835c415023d41a60a580d91711419e25a8508a0cb124c24e83429bdf120c249818a80e705746f7407180e601c424f5063885a0cb415c414d820e0532199c33306bd418626e82ef0966127a828c58117a114be293852f0b390e561d4857d072a0e9a7bbc15704e606220d7cf77013641420d3c1af0926069a82fc5290b89369e2b983b71da536862a1850e8483058c1204c5798ae369c1918da0a017025c8054f8d819e3e3282ec4af083501de031808900ed416e0f080c2a08b09f48225059820a049282bc30300f1415601982cb0bd9409616d80608c67019c81243c7816e18cc1e34193861601e20c4c1890916064a829c1e1017141466eb80c4a09f108c098504d886204c2825c2e305350e7e1cf811ea0930a0416b8296a08f0b841e65045858a0a92821c15f00c14106068814b018a40fe115901b8c92184a805c0cf2036) (ReplayFast.packedGroup 6 0x2b8c1f7834d00a617ac2f4836d0342187c13f8e61081d0ad621988c706ea085c4b086cb167e1a543788e6b211611245a681c912ce2d1a08ac1d30ad609ac21988c706ea085c34a86ef0c7a08744b086cb167e1bc4735908b0a8a1a2c7c281150a3e2d340e484b511c2093c5a38ab513a2136408b88cb12ce2b8c2c482b507762c624b3c4d9087e419c1a28f6c91970d1c7b642178d2a15ac1358433118e0dd43658b3f037e059408a86ef0de61a2c2f1821709823d5c5a684df15f60ef47f290bd1b91085e0e9856b04d61bbc31e821d0de6178c34586f10d3e10cc46383750d962cfc0df8165022a147c5a684b509be063c0c58dc1022206ac090821712ce37244654967887e161c46dcfe520cd147e1ba88c7086609ac0e9851f12ce1f5c1a848cb9f062aba365c375118e10cc2b586cb0d2a1bbc34589611196274420b843f1b922bea465c375086615ac0e98f85049e2382365c3750866045434189d1097604540b281bf031604441ba88c7086615ac0e982210d961bbc34a46cb8a9218e434581ed0b1a093c1de88ca86eb3df41ba82530a86231c135856b0d9623141de8589087e105c46d84a91e8d3df61ba825104a6220a365c6cd0d9617846de8f7c9fcb0d141f542f589ba0bd2782c26b1e9920260698808843b010401f821c967703ec5784b0184a62312463c0fb08662c04463825306e92b6e1f18fe491d71524835443384d62cec21986ef0d162b6c08a8f0486a309ac21986f10d3e1bbc2b581d30b4e0fcc2a28fc11f9223ac47986c301260894111835104fe3b52782cdf3212e421259dcadb022a09ac4628af709623d2c4d5824f1acd2b6e87080fb077a151c2b5826b08661bbc345858d04421624223843f0de6178c33b81d312ce43ac87f841701f62cec56d8f551e0a2c4287fc9cb1392267c25f855d1fb23d544db50e1822a09ac870909701f60ef42a3856b11ba220c87f822103920f642c687bb0d9622d472acdbd1ca9438684b80fb077a045487089cd223a0f6487f511d83921eec88e899ea10b2bcc84289aa9db7151476d50e184d615ac0e982210a92093c2c6868b21c117562d485d4a23b134c7fd50fd83fe0e3c6ff4f838a8a12ac2054127896a07240938188843305940c541279f06062a08ac24d06ea099c87e824d04d6074c2b5812721c21a2c31e86391f0a08842a4906b03de07b410c82170b1a04fc1dd81150c2618b288dc085037e13ac7a44115820a0452881c3bb07d5049e1268375024e099c87ec26313a143be0b284df038206a21bac56b0a86388a093c54906e90456313861f024e3b3408a451f869e23aa1bac24d0ad609ac0e9851f21c21a2c31e863906ea088483581ef0b1a086404b80cf05aa0e2440450ed896a1cca875c34b07d5268626989a0a1bf12c4399437584c6099c126854721be0dd44e850df8ad6388a7a2c4d31c592ae62a381d31571388e0e9826b20ee16cc7118f44a1ab05940d550c18912124428350bf849e243a0bac1750302127a855c4df212931ee58c8c7b13a1429e1f9828d214d090626a824083ab0fe40ea85ee999b151c2c2888b044233327ecc54721813866345854707e638627a2d0771ddd388e36d847d1bd2388a78dc0af01493aee25484289c3338643614e6f89ca3f6263dc22118f538a626c858308a610da6e1ce271e01171683b85c495730884059824f03dd1716777847d08510ad62c182b48b73006405f447b896a141a214c5b904790e3e26c90fc84bf2f3478d41f189b21b2207dca27071e09641c781f10d762cdc0f8838f1e1a0e3c0f886bb07b6378c0b4900301fa171407d825f03e20f942148585079e0e3c0b48f5103ba1aec1ed85a30a622f440e685291dfe400c2b58ab909123cbc41182f108f62c3c1db8bc70d492ae61c781f11ea214c45e8853b1dfe38a4708847a8b8b13a4737447b8a8e2ae4370868b08f5097e270813504bd11ee4e38b33210a2cba12fcd8d197e085469341f19672097c1c7847b04b6161446884bf1ea20f1c0e685c51b860f6425f85c502d23d145998111221e151c3778639138e236411080b303e1370e1c7858511a23d440e68b331b86443a12fc38f04be11ea6c4c22f00c123961f98f1b1e0111ee1c783db11b23bfc86a89c6871f289c1c78e2508f51a961db8547217d1a0e0df86828bab13ac75d447b9502074c2b590ab11ca169c2a3858508f617541e78b39165e10a45878e7707e6112434383b708ce1a943668d8921da082c2c745d5a1562ce42c0c5810ba942ae5138a81071e42ac126826506ea271a855c38f1be62a040e9847b04d610cc6e1d103165d11ee4728b3286eb088413581d30aca169c870847b06e90bfe77282ff082e04746e1802302ba43aa4b3d103086523962c2838f11a312c47a58267039209e411a86f982ae37bc37c464f8246193c31e821688530dac587438f944e2cdc86f8a81071e239485589671d4616141e781d30ad6169c2a388d10dc210a41b583b70d860f6c5e349678a8e259a855c5471de613842bf8b33094a16c437086c9161d0e3e0e988e50b4e13bc1c748e5944e09ac59c44298dc21a2c3718e6b163a2c7c214820b21dd23462d385471c8623441fa88e48727133c1c9496784d225a44b384a50b621b8c3708e6b0d1642ac105842891a3234447388e5088e432a88cc733222f069c0a98ec6a1fb)))) (q (q (ReplayFast.packedGroup 6 0x15c4711467f8ac219fc57946d78a422f42366c3bd07d91aae2528fae8d4b1b742da46879eaa41d456d468389aa058c13682530dd20da233fceff0cfd1a061378f168cff158454180b10ac228a22eccefb0926176233cc257048919ce12b8f0e8cbb0b9c23646598ace12942238fec8a130f44284464f913e02c44494635a21e0d3c6f3462b8a9a0ef42b28efc8c3f072487a4419895e117481d84191cea166a2f7c3231975179e17390428bb70f9c36b45bf88ba072428645b1869612941f586dd0b61155e2b285c6896f099c2df447f8aae3b2223ac06105b60b9419d4453829e04340d1812c889b183c3118f9a881f018c03e43f98c0e02e21fbc16f1e0d0e4684886c11e010e0e0e386f886fb0fec88543758b5a395a1b4c54d1c850bfe0a59062856b022c808429184c61a0a12fc56f1e89090e25990d0847f154436f422584c2090a0fac4b11e95042e08581f481bb08bc06e4219837e086210bc44316c907f60e9864f06d907562bf90cc81bb056405240b1816216bc0fe858501f60f3c1ed83bd1b6102c607d83bd01ba02c41b581fd136e187c46740dd83fa02c41b58216816303740fe85470ad616140e981d5016203ec1e783bd081e2f342a385a70d861a1c37086cd1c8616c46e484a1094a10fc5d588868447136c84a40b18a8e15ac2d381d303aa23942d780dd03fa161407d83cf077a08fc23f83f508ea0fdc1fc8bc70b620f7c37086db0dca0be433b86810d1637a42f1838307020df46e4858d05160b3c21f822504460a4432e86590cb619c42268f4101620e442f3835307e102c64698817016108fe2a385a711ca1b0c34386e10d9a390c2d88dc90942129421f8369175623b20eac1fd0b0a075407d83cf077a2f3210bd0971631075606e81fd0a8e15ac2c281d30b4e1a1c2f786cd0ce603ec1e783bd1b9216341be822106ea075463d85470d0e1b346e4843f077a19fc3618691157e097c10b84db09623f942824217847e085a0eac28b087e15ac0e985a7056a3af44dd81d50886101c4de82ff19fd0dd60fe80fb077a16141e79097069b0f6c6d842ff83fe434a15ac56b03a6169c4e182210b1a1b345e6868684bf15fc33c90cc847f111c22189dc842f276c15a89e083ab26fc15a89ba81bb07f404e8967042e13bc2a3809d0ad6074c2d3825f096e0bfc472840f069a1b8436d86770d161b0c7948de903aa0e0c1c0837d0b1a162423f83f705160b3c111843f089a1aac06e84af1bb21584445877f0161037647888550163094c058823f01ba176a1a6ceab1c8622ca17fc4b704be085c2a3809d0ad6074c2d3862b05fe240c56083750c3e429c1fa89e916d22dbc229841685ff12dc0fe858505fe085c2588f4b096e097c0fe8547013a15ac0e985a70d0e17bc3668635199a2ae4712834c8c5707f404e88d7165a187c258899a86eb085c04e85470ad6169c1db81d304be2b048538b69095e1a1c35286cd0ac20dd212fc21703fa151c04e856b0b0a074c2d384b3096e2714315840f079e097c2a388e5111623c42b086a507ea11d447b8faf08a61b848628dd88c5718ac04e8b548c5712dc10b84b303fa151c04e856b0b0a074c2d38f4b079e2f3434386cd0c5633324e2c4b7042e12cc0fe8547013a15ac2c281d30b4e235c30f89c5079e3d2c596825f84be390a25bc1fd013a0edc58d421783fa02744b38547013a15ac0e985a7096e1b0c10b86e1155d12de07d83bd0b0a07f417fc3cf1799085e07d83bd0a8e02742b581d30b4e1a1c366858d04420bfc5b889e9056a2da410b84b906d315841b442ff81f60ef42a3856b0b4e074c3618691167e432c04e8cc705fe2af42ae84b706d12af655e8fb316c9331e0e985470b4e15ac2f786730d0e1b3459f80fb097a331c2ae8fd8998f0ef42a3856b013a074c2d38cc7056a2d02663c09d169d2cfe0fe809d16350da61de85470d0e0da255fc55d096e1a9210bcb69042e27a2557c5b11c86129447e4391808600fc1c8499b9e9627124b3c36b1635147e28f8f00918f12dc863411d8392098c772811d1f9637bc351816b0326425236ac45308391a5e2218ec50d2e372228fc4430a3d1b2e251863b88923b6c7ed85ea842f12ec2a38263042d07f62c0809d11c6151c0fe80fb077a18ac5aa8e430c6f1b942f183ec8c5702742a384b11e96274c1278ab90c6a18ec6f486d506da41ac4b1843f21bd07f604e88e30a8e15ac2c28b4f0c562d541298e430dc21b6c3458de906da258c07d83db077a37246d88d8d0b1a10fc223820d169232fc0fe8e6e8c57027447180fb077a187c84b89d28c3f151c2b58221157218dc2c645eb89920d2c27a45c984d2244228fcecf1b9110ce7688dc886a312dc2ae83bd0a8e19dc3458350881f15ac11082511eea16321bac58d044227a21b6c1d31d2d0da62f786cd0ce60d468598dc8869b277c853899a85ff151c22490a7157d0ad61f98f7b1db509fe04b85c88483058c11e421d894e331a10bc585023a105c7728f2305fe420421f9049092605942c59001043e3f420d0caf107762bb20b3c1670259045626384f4813b0dd4463843304d615ac0e985a70d96085c34a8961167e1bc437786f309aa058c12083f30a8a1a7c3158e6b0c7a1a2c36185e3013a422c10e8369022a0be415a906b1b92162c2c4822504460ecc1e083bb10622d1c58c835115b6) (q (ReplayFast.packedGroup 6 0xe062b085cb03e208dc1ac800b0a8214845e880fb0a3e3bcc1c08a40846f172c0f889bd01f60d6400585610abe1484240823701620f845048bd11de6148c28486ca87c30d641f0800a89030d64005855f0a4212044fd855b87ca1762240c359001614841f285d906b2002c2b085cb03e2120407d84330abe3bcc54e44338ad6110c219908a8a13159c2b58a4286b30d640f885cb0db214242ad8a1e8a1314240f885cb0ac215041c0c44904c60e02284c55f0b9607c436c85088ab702c453d45098a12288a291ca4701622a7a240c48103e2002c2e5855f0a4237dc48e80b10ce624b2284c0b114fd12062e5856103e203ec4de81138c6e266a000c141037218bc30e8b890002044a213c4db1cbd0d6636b800a83e307c4005852117a22bda145c253085107c600585211fc614242e581f10ac211242548f010dc61a742f585411fde002c1458ea3158507c62b085cb0892142478086e30d3e424408881f100160a2c27485410a4a148c7d6865f158e132471a81b311ad07c655585090b961584254800b0a423c04371869d03e23f8c563428b95e215042b085cb0db2142436384490952002c1458a571fde0f84532428b8a8215842e585090d8e1124254855b0a4e0a2c78086e30dc21a7c735869d0d1623cc057868709ea0d3c4998359155a198c213428b8a82157c2b085cb0a121b1c22484a90b460fcc2ad852709820f6c78086e30dc21a7c34e868b11e602bc145868709ea0d1418a82eb05de12040b189388d0f1314265894912721a1c4a146c7889212a457886c70bd51b66339800a8d8f26ec35b40af8ad21b62005c00b015e2bf20f8c4c903e119fe26c9000884f159c26884268a3f159c28f467989523de4780459187b636da1c0c9bd01f612a47d786e30dc21a7c33b868b212237242c881110a32087c78d8380815f158433c867f0952172c7d786e30d3e42440888541137a1b843458591043e19dc2c48519070202bc741467f8016172c2af8a4f01623bfc55246798b961584224800b169e15842e5844300162d242e5800b0cfe19e45468697816228ca33cc6790a4210fc5ce800b0a52095c790814d106e12d436346958162282a33fc00b15f919e62b085cb0892002c5a785cb0cf21584221843f001614942908afd169202c426c8b9d151a095c790814d03923e547084679801628ca32dcd3d080e33aa321ca4901622a822e8cecf0ba10d6655483590b96294c05889fe86b3157c1ac852100162b0427085d315810d660058ab7155215842e5852109c23c0437086c906b22ac2315c09d1405186e6de8e4c856709bc777428f84de392a11fca69013a28420f8c4491fa5002e2e5856503e21584159800b0a8212a47a3826f013a299c7908944801707c42b08f010b9615940f886db1b7a1b942f186e10d161b8c34f82b3047e0be42b081e10a820a3c578800b1e750a3e2e585650b8e135415988ed1cca0acc2ad85270cfe284c3438a0c80170a3c00583c307d90a3e22581432121002e25482270c86186c32d862b0b12424420483c1051e002c089462b8b0e0fb2159c5cb03e218ac07d41f18abe2bec11f85cb0abe1494291869503e22b8c83081690cca2a2a0f8c6950ac2172c07d856509a6171c377868b1b92110c21f855f0a5214844198b4709b207c421b8b191462027454586791df605cc0b880e105651a562e585610abe26f434a8b4c8ccb0274518423f8b9615942b0855b0abe149c332823f15f63c0436d8dbd1cca171c26984d50d2e3c8433f868714da0274509469792721a1c4a4423f8cca08fc284c55f15f508fe332823f0b9615942b085411e021b8436d868b1b7a171c26184d309aa2bc428489431e42299404e8a0c8a13159477383bb128a2b141f58589038602141a2843f0a1119fe2e585650b8e134c52b809d140119962e580fb0c56172c07d89bd047e13bc2b285610ab6157c293852115062abc255828d0d2e2b8c5a3867f0cca1a1c58c4aaf8abe2ad2541c5cb0aca157c26985c70de6178c6e28ab4937b0ef407d423f8b9615842af8a83221e1124378869f137a2bec11f8ab4937b172c4de856095072abc57b85cb0ac212a42b285410a422a0c5a18ab31e020a3437186e10db61a7c6de84090b8e10fc26184d30d922b7c7aa8b14955f157c5a64a839b8639924edc4d309aa248a4e2c09d113126f66e1910e937717847804915898e13544a548ed9e42245234ac565221e3dcc76d467f8cfe13642718ae88cff2d0c26e8ae68b9723b42b0867f0b96156c78086db1b7a1a5451745cb93763c84476867f0ac23c0436d8dbd0ab6172a4ddc55b1511215626a88548b9b389c2e6499b89523eba48dc3b51ecd19fe2ad867f16a521e648d826b1255172e5178e4d12bd146e43c8e4d112d11f62e685cb08fa146a33fc6d70cfd19d633a868e92cf12d46f7850a8cff19fc2ad896712be266c1378a2e9337156c4768a2f0ab62d2c33f85411e99259e2ad8b4b11da19fc2a089671e9a28ba4b3c9671e422a224b3c26b145d23b62ad855f16a1235e1318f9491a709bc7a6485584da173240bc4410d591dfe1a58faf0dba376a37cc23f0d8216ca374c3b51a8519fe2ad855f16a215842ad85210cfe3f8c2548af9166a2d2c5708faf0696132437186e50d3a178c27a8441168a3bcc6ed8b168cff156c5a945618ac219fc2ad8b3c8dbf) (ReplayFast.packedGroup 6 0x1df40598037006a00e401d81bf191a063425d84c1046e214a479c0fd11db00dc01c8e92846f0a343ed40fd81fa23b402d805d1cee37f411b45d78f3e02c43e244e98f7222e43e240fd91e6175c07e8f5e83631e3c3b18221105d03f602d84e902de004c07e81b11cee04c247ac79f0ef6088443448f38f4a21b44078f210efa088402d823502de00dc4198c7d04b203cc12348ed8f4a203c43680b10f91231e01c803b0972431c20e855908dd22ee0df831a9173157446348b582ca12fc79746678092011424e84910361014e13e80530cce3e2c152484181c2077484c4813805a00f447a47779c3a3d2409646f7811a4152051c0c30016028a33cc9c511fd18960f48c828a73098c05f429d806a0a72292c4850a4a09d46e3453384722232296c27d0549111631280c485930b242f644019bae40321fdc15f1bc10df607d89ac80f7026c404407580ea01ea1abc15f1c2901ee03d8b7a853b10041ff804500d200ac29c853b01ea03c4056407b81f22f5a03ac07500f62ef43fb82df07fa0c8421783ff07f6412c14e8f0b0a5a149447685990ded0a765e18323177d09fe067827e838f123424281c704ee141a0ddc063037501ee03a8357177a11145de83fb07fe412c03d848d092a0df419e8bbf091a0fec24283fd11760a7445c437d891a125424283fd085e0cfc3fa85051d5223e21abcbbd06ae11145e24357892a0a84246807b068a0cf403a88b4853b110428288bc80eb19e45de83fb07fe0df45e98f0b0eee0a7403a8357209623b42998bb301d62de2299c52d0a4a07e413a859d10262d2c5ec88f317890d5e5de807b17a60a7403a8357092a1ddc246833d0a5a21045c180e716ed0d5e14e8f0b0a5a14e41d380f707590a761fd80cc80eb2dcc044802d177a2f4c3bb8b8d007a01ec2468495067a2e2c191829d0fee2ef401d852d0a7214ec299852500b201d407b8b90853b2e2c3bb8b8d1e162e3c168852d0a720fec1fe83ff053a412c04f82f917260eb45c280d307162b3c1ab8ad091db1234242850486fb2ef45e9831106f921062e983e88ff70834820467981e62f5a28fc54b0cf1111616f87f686af1104222835688cf085439243c5833606ea1beceb907b9085e1e289bd0791071e0af85970a3d049609e820f0249062e2468485038e062c49c85068317062c24287330d62054c28f418b8a5a149442089330b35056e0ad8ba906fa2eec10583fd0802062c0ad821717b2123424b83fb07fa24cc0d481c311da119a1bec97107fa10041be81350ff6247a1bec15b0a5a123424b84850a4a06a4499859b0a0e0df24b8c15b12e20724476497183920df61fe8a4507f628fc1be8a4c91db14b41fd83fd0a4a23b42cd496d92da012424684971cf625b629d8a00842f056c29684850a4a10fc399859b042d24ce1fe840102a604c230ec4d113d22654129888a89a3134412a824f1549134648182511151062e09a8b9a82b7062c5ec896d0316123424b84851266056c30e896d043e125c29d83fd036638fc0e48b6b14922a842ba84d104d218fa0adc61d12da282c0c5848d0a761214292897102b625d411890e5042e141439982e50e9a01824bac15b046a266c0df897493371494242896d1b8e282c0c5848d0a0a1ccc02a82e50e9a37c24b8c48512da062c246849712670fec2008507042e08cc118900e8c3b24cc118899b07f61494242896d1b8e26ec24b853b07fa38fc4b882510c3a2a6a4b8cbb312db062c5ec8841142609c40c589fb12da1fee5cd87fb177525b61fd83fd12e225d4220896c9417062c29685250b3228345054a13891a125c13881a8941b062c242848d1d01282e5ec821792660fec1fe8b4b042e2daa3bbc3fb07fe1dda420c3fd08022102500c6f9213126ee1fd83fd137507e60fc80c28df303840718e3a8aa3154437c45c98b9226523fdc1971745062e50082310ff6125c242827304ee062a500c3fd07f6119c0af851f091a42524fdc48d090a39f237cc4a90df1278e7f486ac8ba317442c546af82a604ba0e3c1c1038e1aba4ddd09d16d1266e1fd83fd13be11044f1494983a209440f6493982a61aba499c3fd126611242208b6c92670fec1fe8b6316cd23ce2798ba286fb110c1be48ed8b3a0ba46f248d785ca0d92369c6d3166920ce85a871c8a3f0b9c28f46d993d2240c0598b0c8daf122c24985068da703ec58146cb85ca0182363c9bd0b191a1e231846500c119662a186588ce736ac6d2832318bd198e1a58daa8cbf01641e6463b89ba012c02282ef1cc518de6018cdb01ce3242317cdf50da5155e26985568c3b110454245d989c215fc21e45cb88ae42c22d9c255099d158612a8f1f217207ca2afc7e90fce00aa2adc079096a40aa291c04b2049144626a851088ef09ac36243e18ae60f820fec57503f90bce1f984a905e63a92180c6db0b6d0bf6180847705f9147e1fe83fb08d9145630d86da8a23388428885151b95144671685111c4114261358ff6899f12942d944818ae23f7a11bc165046d05c60ed817104950f862678e1e876f15b428743818aaa02cc0f94359895a3b6211bc4e91ce107c64de8b5f076a2caa089c3db1b5d002e005852117a2172c0f880fb046e3f8c2b483b70ac2157c0898b4d094618ec5714113876e044a11bc1f10016172c2b0852106b203ec11b851f070202c42ad8ef31509))) (q (ReplayFast.packedGroup 6 0x11fc0f08624881711fc0f08267006e016c2d28c8482c3058449c425b8eb602c43a84237846e015423f886d108a00dc02e880f07aa0ef44198c92846f015423f886d1172214c02d805d03ea3f54238836710ce1f6c224897083c7048c1f041618892110c42c4055884211fc11b851d0eea099c25f8f2f02d21f0c02a824f0e3101560f1842108fe08dc13384bf1e5e05a43e1826d1172213402a8b4b0946124c0b0831b036614743ba84d5051a1acc2b1856d0ca2369c42d4237884208dc12d84bf142508de210851d081608dc0d985188817159402a81e30f7e1dcc146824f0e2d08de21088b90aca14740f1823704ce102c274876d051a093c388440b80b6015402e842111721614238856503c6135401b8545094611247e084f71fba09b435c87550caa12e4205451da12e108621081e3046e00e43cf826f19f1108611b81e3006e10840d9831b04b2098c38d87c50ef609b440580b31915108621081e309aa08dc01b80390a3a1dec36a82310f3e1f140528163049a194a28ec421046e015443181e301fa004c02d88f310a2128c28e816102c61f1412c8f2f025a1e7c2418e4d0de239ac34e907112ea217421f866e8a3b08dc02a8863084223cc42884a3006e00ec28e861b0d6a25d42038c8d03d607a46b482711ab1147611b805510c6108447988510946078c26a8037007200ec63b831b0cb607ac12c84f70f8a1ad4136851c884308dc434823700aa218c0f1842110a2192c7e0442180aa08dc43181e3007200ec25d8ee5084210743bd8541087e41f43cf461b846e078c30d879e8c9709bc3cf462580b6169631282350b49189601b803903ca079c63745a5806e00e467881eb18fd0a360e88f8480ab00d401c86a3046e099c25a828d00aa21a2146c237006a00e4146869b0f890a362b2824d03c608dc7c281d104c61dea0f1c1e301fa08dc84b874683c708dc07e87470e42078c3a084b1051a169437d428d81fa1c8401b86250e5e0a34642462581fa08dc133874683c703f40f1872e8b4b03f4126824f1e5e05a4393451984ce0c6a0f1c0fd0e4203f411b874711721cec25184c709de154c01b80350072016c02e8267031206cc23f874308e2078c2b284491fba12e60f2862483c703f411b874711721cec25184ef0aa60fcc2d28037007200ec02d805d0e8611c42b284491f8e102c6368cfb0d320ddc0f1428d81661bea11bc519051a12e411b80fd0c961c9c78287228c97146438444b98a8215342a584b90ff1146614683af806a00e40b482591ffd0a363b1828d04de1e3a146c28d046e14641d787890f36438c76b43af851a0ebc7a682368a330a341d78237098e41a43c643af8a861534403428d875e1b543e6864b0a9e08dc25280391f7e39247a686db0f2e1e346de909f1c5e1e5428c828d1dd61c023e6c2370f9a14443c4476381fa1cd21d7c23701fa1c24395872f0e4e3b5c36d8dbd075d1c2611b87090f5e1e0c2a688d28e1308dc252826d0942094c3848237098e153483487008c9708dc3a8875b0a2315347a644a184da14421d7c5090e45090e1a78da8846f200c5058035007208dc12686a2846f0ebc32584a109aa090c11b84ad1dde15c43c6464b8a9e1d6a250c243046e03f4390854f096a12b401a80390d3607247568727031a07440b08428848703f4121826d0e69090e07e80350072090c34d8726848709bc3258782846f0ebc11b88030942090a325c03500721a6a250c0fd006a00e4397826d0d361eba121c4b501fa00e401d824309521cbc3fc841d094210fc3ff8e470de239ac325878c84871d8c2a78a0d1e06090a506c5af0aca28322e5c4d90b95200e1d78802942705a47974a0d896a01544034237846e282e13187988a23058c2884799806a00e43514237806e00e41318799014a08c411b43af875e1e3a500c4b500a927ee25784a0848703f401a803b1ec638b439584d304861cb24ddc26d1ea51ea601c803b095e1074250843f0c96216a36ac0370072002c12b8ddc894300e401d86d4875f00d401c882b075e20bc04e869b0f610ebe02d80fd002604b42d78e9d00aa12842a680fd0e6a0ebc4134237801600dc01a8039046e02741318ddd0d461efa11bc03500722d2c13186a281fb1e3c11b87a90a9a03f42b88e95105622ee72d88b59c4e3efa2ebc0371d0508de11b85d7116a1f122ebc5d7116a1e7a2ebc0fd04d6175a3ecc00b1de1175e3d485d7006e00d401c803b02ca22d445d81bf11e62144131871b031a1dec05984c10fb20a3464344b9807200ec25c842092eb131c27b48f3807200ec47947a98f52175c01c803b11e61fe23d4c7a9117622d41268ea510151ea636d8dbd01fa1e3474a88030a1225d22ebc82f01fa175c11b87af013a1e322ebc2370bae093445d45d78bae20bc2a18035007226ec0b28e95037e1efc0c684cf098212ec37187a9214a1ee24ddc0fd0bae20bc2a185650b4a00d401c809d02ca3a5445d81bf0f32098c0c684cf0ea212ec37186e103a21e5434f8e189337129428745d7916a175a4bac2370f5d175e40588690bae3c8447a805b046a1dec01b8e7f18fd25c601a803b181a366c17d8dac9273111c42445d18a8607ac0f485d0926712bc21048f987e63a3211bc259117503f607e8df9046d1dfe252877e916b099c45a4237846e1c72479c5591e1108de479880f02ca) (q (ReplayFast.packedGroup 6 0x26c06f42b9826604d402f80290571003e007896c8997003c37c44b9801e1a1a257c00f0a451066007841888eb003c23a42f5801e0bd2253c00f1b1101ce007807286df003c1b74479801e1b42238c00f1ce9072e00781ca85e3003c178446f801e3832236c00f1c0900ae007802a80c3003c030425f8246097a235c2c300a5116e43c826f04da27e212fc3e10d4e097a22cc1331e22054c2cf44438b9a133a21cc00f0d9508fe06880c481f703ec11f437f8a960dfa1fbc5ad07ed10a601e86f6883b153c4a4440f8a9e16ca0fec26903f9102623f88d086c315141b040b5813202d2201c2c30a5904e609c905887fb0224207420180160802103c00b040d080e0058202875f00fc660438583920964847437f8b4623920d0c9bd03410dce2a7907886c315947e443258a9241fa18dc03320590c6600782e902ba018211ec5e10c9a07447de847904790c5e28a8eaa85e715547b442ed8906122419e42eb8a42149c1d642a58716315a149ccb5064632e2145c6ab1c4e38e205ac0e9016908160058204802312cc2e58e9d07fa121c74d8ff50022114c709850084e3116c74c425b801e37c211bc00f0bcd001e2fd865700fe001c152421d81aa07a411341d584fa0b0c14941cd805a02442f441b180f2060c815419d8ad20eec76d41918456032e80d80ca82c3066c0cc8d1c823f30d46168197189503f60df8f49034e386c6f7408780623d8202dc0d3018d01561a7834914b900e61c2851306fd00de25f8189031e042408f4035895e11748374015841a4032009cd8517f20bec6c04011896613641ae84590a09003e0078011039a002c13190e48023015400780110f4a098c009401182c2005401b854b0952015407e80110e961aa40b1842904a61c72008c011049a004e007800b21ca14c401a80390ba6120c24981908023058401b80151d4a1b6c6f480110dc21a2c043821f00b603f4009812d0a960db42b584430b15004600880fd0e860db43cd416182c20054780803682c305843c180110f8615ac07e872700aa1f24043821f00b6004c0968015006e152c25483f30b461b8c370869f1cd61a2c361908b150a10e421f84090b1e0dcc3d74087801e00e42eb403b84d20a2a01bc161001e00ec01b8ee50f7101762a18e34806f003c02a80fd006e00d400980390076016c02e819d1dca215c1318087025a1e5405286a3036609a410f8231211a212c21c84cb097221220cec00f01fa00ec772873a82c31b540074015802a021e043800e802b003c11b803b1dca00540e48862802b003c00a81b3010f098c18d4015846e2144277805b00ba0044238823701fa1d1c265805510de003c009805b0daa1f14096879f02c609a421c862910b90046476800f833a11b4201823701fa00dc01c80111cee06c40b08087001e1d1c395873d094a00543a18567193617446834161807200ec20f90830839003e0d8801300b603f42368e77025e058400741b188da39dc12d805b00ba087423541619b22067c695408788da39dc008819d04b60584043801510b61104426401588da06c412d8014810f1f4c22087d0801f003c07e81b1010e3134009805b01fa11b473b812f001e06c40438403006e00e46188c271826065c0f581e91872311c1388c3e802b00d401d805d1ffa0d9418b401184b60bac4258013001e00440d880150abe03f43a084d700ba0d940ea42eb833a096c3ea846d00b6017473b88c683ab00ec01a819d04b61f5411b88630b4603f43a08403075e13043df831904a2058c17582f2833b06c40ce825b0fce07541a787e0843b00e401d805b00ba23cc25d846f0839075611b81b1033a1fbc25684030a9e096c07e872d00ba0be41b0846d001e021c009805b03aa06cc18d824d04b21eac0e881630852066c0cb8e7709d107560ce81b1046e1fbc20181d50d6e178425341d5833a06c407e872d04b61f9c26582370fde12b427c419d81fa096c0ce87410692132411b8747095a0bb402e81b105f20d842368403002600e402d84f7094e1b8c335869d064a13d4150843f043a0754097873d084a339227bc03b1b25129e2568fb8843b03f401c803b087e101c856419d84b620ac02e825b03620be41b0800f01fa021c01c834909ee2e545cb8c2319ee129c0cd819d043a179435a44f7806e324420181e91aba100c0f582731add13a60978c2a836301540d88836881709a483d41b19fc615e42bf840b04b6100c2a780fd0e6a20ac0d8882f0f1e31cc41344b98aea18fa205c25b046e218c07e874708060f9c79e8ef50f3e21a447a885d0a9231ca201c25b0ee601543be801500ba100c3b4840b0ebe3f8c73b83650eb20adc3b8834b0546367a205c0550b021df2201c25b0ee603f439080550efa004c02d805d0afe15e409787710eea11bc758875084b7096c3cc82590806102c3cc824d0f1e12e407e87430f8621341b68e8b0f5112e60e782210ad612e407e803900761fe43d7872f095e27ec20e82690ffe10fc73644b981621ec2201c40308db015441b444380aa03f43a5843f088610e439e44038806016c02e84b503922f0423684218afe2f42205c03500721d4412d87750d361d54058875a84b7280411bc2671ba2102c1338237006e00e421080a50eea1aec12d87548843425c02d82348817099c01c805b03c211fc205842119ea07a411a8d528843) (ReplayFast.packedGroup 6 0x3cf22e9c0e303b600aa02ac0f300aa13bc46b85db079d015602a83cf08fe0f3c2bc85d307b6411c85047118e22352a38ec3db0df91c6e07380e917ed1c66260818e8e2f330c65184f319751c4668684251a7d1c3e2798d90889b11340a6818c8e1b07a434340038116000a2fbc215041e355a1ebccb31942082c654434987ae1bf20b0c5f7181101560b084ef079e11fc1a485db07ae3d6c6c68d7919be36a411c80548e13080405f41f983f231da0b0c161079d07e664d84f3192105860b085790e1207e41e68ded07bd1c260b085790b561b7237ecda91a8e13cc6dc46dd97a6028a1a4c2e506cd058613a847f07ae0f3417485790ba6138407c851d09de176c1b18df704e6166c005813302c2047c0c28349121233f436e8c8e82c313bc1b180f704ea1bf43848349023f058408f870d1a711c266478c0101ce336231fc0d10e1112166ff863f04090c762428495063919ee80181dd0cf505ce0b9802a8e1b067c6844709841e000a382c88511d20944450470391fe2294128888882c3058408f42a78fea0a9a380c14f0c7d1bf61a383ff11251bee7da80788913122478a45b3890643e21a3c4ef0b660d1c1a588aa8df328ec1a58a088def32946a682151a1d1b563c9834b0f151b3e36a86cf190207a467946dd83d2356a36ac6cf03ce079463446d1894a3f9c267c54f099d1b3e6768c7903d6353a1ffc3ff1aaa32c41078d1a87ff0ffc653820b193d0ffe10682151a21077e1ff81de808300fc020803d182d1b2e024814f00c11b1e0248060824b04140924119823208bc05246c1841e08a227ec04500c113ee17483d288e713f423984fa869313bc4988349126d1ae61858fc48d6f025c06446b581e64192164c04305911aa604d84e88013002409243d18e66070c1e846a78c5a3d947c645ff80663b52255c22f0955100e19186330bfe100a350c6a11a5a050467746a18286051c673469f9a2604ec69841d58c12075233cc679114d1a6e25782e91dd91a660a7812c8d0f033c10680150d0b406c113467b9e4a00aa001c199000519be6d48c0905f6365a335cc3b064634fa334c09d11f9196e0ae846c8cab0f9479e44199196155a1fbc5590831003e00783f6890337a46de81d304d6120220acf2d1c990d5e022843880f7026c168807b047b26f411e42e3891e126419e42a7892a123419e4283864618cc2ff82a68413012c16e835682370c2c16f8193179e0184011811b0edd05d6083820900920b8c20a817505e20a0a329c2f31dd23c7a328ce391e86246a325c3b51bce38e22dbc4eb0b6d18fe08781308c5309a444d4625998208346b1461b83a2074c4c345f18ae215b42b78a1c8b9307442e445e7898e26822f2cc0519ba039c64a45d785de138c19e45d184da3ec22e6cff900c117260e789f28b7f01240a980608b6f0214763429f9ad20a7c6b7434992d20d2449e4347869e0d1c45e45b391ce22b41a488b68b4b08c47e880a30149168e13788748b1f238c44f826b112516362988e3e80ab015452a834b14a115d66658cdb09e6338a2b0c08507a1154e0728ff88a8f15f486c85988a5b14b454a8a3d04d225aa296c52d124e09bc4f9452d84da09ac48b4523a06640d4072451d80be0f3228cc7370f2207f4414451593fa073c4ca45058afa27c2280c54f04a21b7a27cc24f051913de1f786dd0b6d07760ee80e1048913d62a386c6899b08842b5858c899322d471c44bb83a223e214dc4cd098e25ba142c2e3050a0a6a258c5c904d609bc482444d82ca059a222c20103b204b20bcc179079340ac82b42af805a023c2f6423d81a60f24342805a80fb094411e400589920d2c1574003827611342fc807d0006001422244ab84f20554100442f85b20cbc1af441b8ae2290a208c0d9203d1036258850a86b3375c81e42af87d6432427a4249805a00c4019802f18d62f841888c6683e73cc47fe403584b211fc1268031005e00d41318831055e1c0c3a9854f04923b6437086390a0207ca124c825005a12a425287b704921ef2157c47f04c620c412683590dfa153c85d82ae86b311fc1318831006200bc1ac87610a9e1582124d10d0b7e14ac22e830704910d660e881d30e9d0bf617985550a3101d62528f6b1c7100d6131847f09f201d41ee8034855f153c282407590861d9c3da83590e1900d6412847f09f200d4126807509ee1034208851510c101d6412803300ea00b40178559097610bc17e8dd9083637fc0c28be916ea2f8c603842517fe385c36782ab055e40ba17ec03105f910be412802d0062092417ec2fd030a340a17ec02d006200cc5f3841517f9092625d85591bb2106c2178dff030a2ffc5f48425180d00d61268825005a072425a824909ee14ac01a845d207637fc0c284dd17d2301c217842517fd092601680330956104435086550cd21b8417e82491d4a0d142f887ec89ef1c3c28e87b6882313dc25584110ef11476427876b06b3153c1ac90b90a0913e6018802f0fae1c143ab84f90f4d14661b5867a8a03073c3c0440d881a3f5c01680330a0113de0188033095213da28ac6c11d49144e2bc859c8947117420b440d8946103212fc26f04bd1416018802f04a2441a206c031006611042064501869e0bf2208c0310066154c20844f98a9e07442b04249805a00cc12444f78a961042274c0d1041a08fc80d8e0a89af))))) (q (q (q (ReplayFast.packedGroup 6 0xa5e2c1867e82e72d74548809d147105c614b88cc815b02b40b8817304950a5e45480b111350a3626d90928483137c88c41df82ca43b426f8752837b0ba4172850c8377027451d4039953e27941468972800b11fc00283db17a5001612c8581000a072401c400588fe00e41e580050376201423c41bb800a09345a78b4d150e153436f8a2c82c7153c4d640d5895a128201cc58104b200e201dc19b037500e61318039007615f41ce84870146093406a81bd079615f40b183b108fe0f7c21f85970482325c6b08297053a241c0ef8946853b09b42508373095a265a14bc98b14d6077e0f48390837b11fc40684b90761035601c839d096a035414e4163890e15642958ef703be0a5a06ac39d08fe00e41ef803b0afa121c05183cb000a09340b180d508ba119421f84b9107615443e740d58a9a165c2c2824d07663d3c6a38c971ac21b9406a81470bc60c9c36f822b0c8e18c40de809307e10c9e3d984b88483137c0b28ea70971058e23f8835097100e61ce803b0072098c2be83cb049a0ecc0b182410a1a43b41a28af1064e0d642cd825b0ba21d741b9873086b315041ac43278766262c2a78358848312cc74d87bb08ba12e43ee87fd1002134c254854b076d058e2598e9b08fe26cc539880d160e074425c856d21da3e144a7403984c609041ce84b31d3600ec126841b0a1a43b413984430afa0ecc2cd8559068a1184296803912b615340b18327130227540e98eba864f41ec2548b2e80732a144c789f3151e249c05985c902463a9437186e11cd619dc31c83270072101c1c044619dc23d3a221c89f0a9a3d3c36f86db10fe21cc6f489ba883709042a6839d09663a6c3dd803b049a0ecc22e84b90f66106c41184b31e9e1a0c37285e307d60d14358873688371c1c389871509a612a41db4241873a12cc74d803b08fe20d425c90ed08fe093413189611516261413682411ce61bd4723841b21e500ee12c826300750ec625a829d8a1a141c26e903080770f2c1ce83b1088612d42be803b14ea20444da84b90e66254412d806108c22c14254840b142d00ee25a857d151a20e425c873304b60184230829d0a9a11ac4ef8911130e12a40b1803a88d728cc4b1840b09522d02221c4b5079622a4445871f0afa110c399887d04b6018423088f10952102c44d44438e3e12e21d8c26308fe1b64221439d84b2098c1ce8005049a030c1d8846b135e1264537446b88fe153428a846b0a9a1b7c27888948a2b264445184f181660f6c64b44998a9e1b7c50a446b8dbe260a221c3db1c9d0ec623f800516990e760028b4e86b31a941f5407780ee17cc1fe4349894a12821a3c20d18fd001613a8004868707a4675433f9b2a065c0cd8c32865f34c46518c770d0e34ea141c2c505050ca66458bfb01ce335a18fc8c1117e227404e888e800b001413383da863b09f416182a8800f18b40038610861f11fc1ed42a7898e110a0eccf1103b1038607085d2853b186c28a4285894a17aa10ec143043906e6067831e835b0a9c19f41a9819e1ada08cc263023100060188000819b1c3c6c3400584e6001204ac32106b100f60c284e8800b001483a83d505ca1bf2002c343000a099c0dc803585ca0f52002c267000a13bc1e5857d006a03e407a829d09fa3704066818702f600f438e8fb7214216fc0d48b7c807b235c19783290a6a0ec201ac2670ea20f2c2c280350e3a16fc08f8da9192e35846a38cdf18ba3634693872701aa051c80a820b0bf219141154035800a1d441e584ef0a7e0d9c46b830f06420f8c7fc8101066a0e7409b9065050a383c01a803d192e35846a38c5d1b4602546cb403d808600f4629409581aa022c2354005812a06b4002831d069241d41a1c57d17aa1b7218ec00504ca030a04ac1ad000a0e1c18982e10fee0f542be8094835b13bc17281ad06cd0a162478499068506b600282e5070e0f542be81ad012b161404f80c3017a078404a873d01462e1c5d380d1018e051c80d822c835b3c2c18e416181f236da002c74f050a1d2c002816120ea1c82002c2850ea20d1c1e58005050a1d4418980f901ea03342e64005850a1d44002834702c3436c1894005850a1d441a382850dfa3e5c3a882f907963e8c1d981ad0b7e047c37e843f1b52351c2ed816109e2001443b44618ab211842cd474b850a11fc3a543479b52176c1a3474ba0ea1bf2142c74f0eb103362be874b0b36118414280cc8eb313bc46b475781361fea3aac52121ad1d4e2df81a88e8732643a18d628ea303cc6db474f87c636da066c0cd076117f659a80fb0da506e683a871c8103022c04085fd03710d666048c9718ba32fc1ac862c8e9715f42938dbf0761125669d8ca3041a34c2246c43105710cfe24a848d067d1d1e1f1833a8e8707a468244e9992e35846a38cbf1b1a337c681809903d213a23a0cdab1b763522001ccc11932358c62f8d8f1a9234a4067820d000505860b08c5c89d713ac880906c88b7116c3a08aa304d229323a0c45b12f1120e241848b035113ce449809d113d0c5669a8d7b09e635b20ecc14d026a076410042ed85de0bb418a473d97422e7c051473b83ba075c05f4735981e2f6c0738c1c8e5f008408686be8e5b23bc05e472b9526093c4ec4727811a024c61d4723811e02446a0405580aa0f3a390c4ef06c60d222edccdf192e039c604405580aa) (q (ReplayFast.packedGroup 6 0xf8459b81f302c603ec1fb85310af2004c1268e41049a136c2c584ab0392186c08e865d2125004e0b981630026042a0b9c0fb02c605cc1f38e5282e703ec1fb8579166a150c0f981630b6a1b8c36d8e6b161e05cc56c8315166105ce6f4837f02e60f1c4f943f782c62f4407d43c7950a078c49341f381f610840b1417382e629720b1c41b16662cdc0b180fb03e6105425280fb0af23f8c00983f7087e0f1c2cc441581f613847fe43f7961e271c56c8b3113c63b620b1c41b02c603ec0098f3482c72cdc540841b01f6162c6fc81630db60dfe6f4895b06da289a07dc0fb11b1071e298859c81f703ec59c418f896a05a46f181c904b244240c7410b9dfe0e140e482591ea209e42988383021636d411a40fb838e3bfc07d416382c616d20e3c0fb044a03ec0e385ad02d212d47a88de30392096429d818f221241841f4837f1af9071e0e383e188fe106a0e3c0fb1dfe071c58f8b211372131c0b184a504aa11da0e3cb33038e0dfe59b8255138d0ace2a782b281f7172407d4241810a1584120431583860f843568121087e120c3994173927a0db450340fb95022cdc07d8b2304a605cc51e81d30aee1b4c581836b0d8a0dfc2968b590377137c0dd4289822241720ddc1c1207503ee18a8289037605cc00980fb0386137c118859f08c6119427e9116862b0a240098f3901f703ec59a428984a60a2424881630dc21b7c1b48a10851312ec0b981bb09be094c2fe81631d3a15ec36f8049143628444c0836906d61b8424c83f7146906ee1298173097614b40dd841b04a60a2448b86df0a96128c4b242898d062bc20ddc1bb03a2074c4c041bb9f0a17142a7890a82e72ce41448b3502e60a2459a81bb15260a462a188b5221d06ee1448b3503760a2459a854304a6107a144cb3905120c545488a7915262a1471c86f10dda39ac2f0840f131e27cc24e8a8f0522105c493843f082912768388817124e446c52e431596660a2459b8315098e171c37685e104a63f3a144c01305122a4453c8a931c721bb42f0840f131e13ac867428980260a245ad8a3904a61b7c2a7854b13ae13ac5ab4289802612742758b370976131c14485c689d7002c2bd8ef88513094c144449d8976131c2e386ed0bc22cdc2078369135912460b186df1436260451b90f1142111de25d850e82c715340b1441f898e12ec4cd439f8a863fac7ae43578aee074c36143158ade15b458e40a98a6202a2144c6ed0bc20a2217bc253094a16ea144cea5165d071e2b784c70b8e124459b41ad829a33d2009c3cf0026165c13b8233095e13ac14481bd090e143486086d7038e172c12d835705ee06b2144c013046608c413b847f04e616542cb83cd0cbe411c172831501e60e7c12382450cf61274144439f85ca162c38e8476862b0c54801839f07b6107c37e8d0116ad0c562c5831508ed13ee045863e85db066c0cf8d0a85c733245f680e718e90a2629e828880270f3c009825f88fe16420d6c049034e097a056c1c904f1004e27d83cf0b260f9c009827901e603e407b81ad048e091439d8493093a14c429e80ad0cb60cf20d6c279035a208c18c41ad835a11fc1e6904707b60b6c17641ad84f206fc23f8585035a0f741e682db05c619142c585a50a5a23640bf8bf901d63352322cd771aca33446a887571959164e009827907d201540e48b328a73359c6bf8c851aa632bc74f814b0d0d004e00984fb85ca0f32275c0551d422cca23bcb5d163e2d6c57f8a3908ee2a42248c4a51ed503360668d3a815b166c1e6865f0a520a24056401380260c4e18783ce8027191400983e904ea03e433484ea802719141f484910a72411c189864504ea03e40d6866d00260f4c27d81bd0dfa19bc55d40138b261434009466d814616b42968bb880270c4c2c986fd16ba25a455d8a3904de004a323cd8d197e35846a386a919bd14e6322853907d1097e41f88150f26211c3f1825f0e7114e607984910c8a09d407c86470a720f3c2c9850d0dfa2d744738969147209bc19345398a723b7c1e6464784ea138c29cc5390a3a04ca29cc11f0bb621da248c64501f20fa432390470cda124437d801f0a7119b60d6866d00f2061c5ea902a8cdb0bbc19e86698a3a12ba323c0f304ea03dc01e464580aa09d45998ea1037a0f4a321c089035d18c609e81471a19186e0e4847a8be72b241dd8ac2877b17cc1de83b5138117ce4d483bb1361174e03383c48ba326cc1da89c28b9b083411f45c988fe17f22c5c7050e561c141298255131d128612984a0869309441a44583876a23522a8c8c90776230a2a2c1a115f1001e1c58006880f101c5a54541849e2982268c4d1132a094c4f4453f9e26221c47d8251114514d62f885c68a5714ac1de83b512ad14ae4a683bb128506ae0b78e78825704ac0d5451782a2059a14ec8a7053a23fa28ac5431eb1141e2a2858a89e321ec85f892c8997145c03586bc897715bc2b88a1a8933169c25d44978cea0faa0f8c1f115de0eec1da8b0a88d70d740304461829217b2221c3e91b65106e59d8b34837706ec54944078c862c2217bc4b505ed05c60b889008497125c29d84cb04950fc64bd8e8915490ec61d88b4a876f19b42ab43b1914619a444a439d99c2302c0738c98870307fc7148dfe86b30c0c2854327991233540738bf8853b271448141df8392077a0ddc1bb16c1) (ReplayFast.packedGroup 6 0x2cc0088ae316a2152475a86ef0d160eec2668a3081670044007811d0a9e02cc2b78ee71e3e1b6c6de8eb515c20eec1f6415b87ea15cc17e4011801e056c0bc8b19001e056c0bc8f1f0db636f41f4801109a613ac2e340119e3e1b6c6de8e65162606640088ad2833338dc501410b82d209640e4810b0c3e09e40de8233066905e60bc8199023a3ad4377867705e62bea0cccae302f3153c2648f1f0db636f47328eb515ba0fa40088ade82b72c6c089c0b316a900460088e5081ab125c17940b3823a3c7c370867705e62bf2057c2f31e7e37aa040c0b3192501d61e78112801f03ec00740398a921332007c00f096a137401c85a91d72072425b8267081a157430d910d024e05e40ac80368073098400784dd00ea04740e4911b007218ec06a8351096a02bc4e789d10ade150c040815b21e6242206ac24b1c8900e688d81c909ba047401c8351096a02bc4e7815b13a2094c4cc80d5121102be2b78333015e076a01ccde304b2132c01c415b8ade264c482854309aa02042e340e1882a24b2040c3bb0dde1bcc34585e3010102be2a483bb0ade3c7c77386e107d61a2c1a290bd015d0206057843f11b500e626e8e45031d003e130808105de01d408e800f0baa00e41a882ef0baa3a441928b1480730bbc2ea80e1069e15bc71c86ef02b61a2c33b803913560ac44e7415b9c721bbc33b856f05e612ac53340e18ade3ae42d484c102d239147488e0f098614d437786770d1600e457b82f3139900e601c82f3139206744e740398a8a2be476d8af2801f098403a800f223600e415980e11382270c2b28577117503860ad85490aca22ec53f84f912b100e62b780e10a7e0c5c01c40e18ade38e437685e101c226340ed825309cd038671c86ed0bc215bc20781da801f098404084c105de01d408e85ad02d2003c70780e103322c52070c29b0ade171c37685e1069a07cc07089d10a8613221a6c29b169603844e7426180ea0474130834d1636099c4e981f1079e2a342d3824f03a22eb45a9856905fa2bf21a6c075023a2c6c5a983bb06930f3c1a64261844a10f2040c075023a0204130911b06920d42159cb4b137e1594159435194ee26dc58b856509f2254a1a4c349069f2a1c4e6856f09f225721a4c349139e0eec31a8998869338e4377868b0ade0ccc1dd8549099a18d44f584f912690cce2b78a8909f2257a130c333097e09841ec905f1ea10cce1ee82591bc6442405d80ec856729ec27c895485630dac1a8415b969629f4594834912ad020603a811d0102056c58d89d3151a093c1338b5307760f3c1ec8d7082b701d408e8b1b07ba2d4c1dd8db1169e2adc81c8242810308941ee82590b1235e203ac081221a01d40ad428f9a5e33a40f48c7482b72c5423f911b02b5066688d84c10b5a05a412c8e0f1c7e17c4715836d07b60a3a0adc9b716323eec1a786da80eb056c040811d223611fc03a911b08fe13042b785ad02d2383c14d85c70dda17840cc81f3939a3c7c5a641998b5a13040b48e0f05360964801813508fe03844bf89090d02272a070c56f0b8e1bb42f086ef0cee0bcc158407581c201d4278825504a6241203ac56f00ea00e4487894f01661554328407580ea2434329894a81c315bc26a85c70dda1bcc2f085e301c2066478982b30d5607ca0ccc56f09aa171c37985e301c20664159c5d107d906662b784d50b8e1bb42f0807508423d3c53740e18ade13542e386ed0bc21bbc33b84f905e63c7c539408188fe03841ee84dd064212d488d90950392186c1ad8e9b08ca04cc6db8d471a4e0ccc09d8c5d03320202070c47f02b603841598b15223626dc58c8fbb0db637a44a989bb14ed0ace070815b22360acc5a68317939a15bc78f86db1b7a25748798a8685670acc0b18074856715bc0edc3c7151503861ee815b0566446c6f18f5103b6038409a85f1051e0db418b89be86db0db44db428f94462c94147895886db153c45d434f9b7a13f2159c11d07ba056c88d8de31ea2076c070813505360acc484897f051e272a159c2b3169a0c5e2a78ab312ba0c5c51642b39c720acc376834f0bc2192c158c40f15f50a562ac845f0529056e23f911b06da1374886861b08ca056c243855b096a072474d844d07ba0ac4693436d89c6446c1b64343868634c21b6c4d116aa2d3c7e786db1bd22a341b68a3289c711fc21ec58904b20f6c6bc42b192c62d240918a3281c314c4271843d20020ac4070458996aa09544e9416d82da171a15dc029057505b62b7816c8aef150c2a789c089fb2c6c27e89528adb078c5a145618a863efa29dc557162d143e0918d1889fb393450c44eb8ae22862273c4c7094a103c6d089ce893302cc24c43259636286458b8953136e0c9458842b3956a2adc4cc893513fe12942b78255056512ee50c8aed01622c5a255c4f91289128e0588a04893b1a5c5a94499907a030c5bf416d8aca15c4510412b82da04aa076cc091af203b464b44919d0e0fc2240cb510cca2d5223bc5430b11108634184f9135d107e3158ad4831b137c25a816521de3d246e090fd0319105648e809d12ed0dfe0e8837e87ef2bac34a8aca839701840e5827087c3250449f809d12250db61b68962878f274427c89608603120483b830086ff02cc41e41f384a6262a0b9c25504a626220b1c25504a6263208ec01311b103ee1f384e68027))) (q (ReplayFast.packedGroup 6 0x16420c6cc9719be03a46bc403d84f203dc07980c307b600f42ed418b83163502031c1f90c5a1c5a001c06301de0724037800282f7012c236806105b21432001c1c9000504d61f089228007003c13c8305000606f41ea4095867e34ec686819f1875000e03180bb000644241ef809504ea03b204ac00f05e6168403180bb075203c4001904907be44240c88387026a06ac0bd814d126607dc28690c105b2025480c417b80c603c400183df053504d603180f100060f7c0c681350535000e0e482f300c6003c1d480f11cce12cc025800303560f6c0bd82b1057209c4235417b84c2357a001c2f300c602ec07884b302f604d400142f381e6018a12ac57d0a5e0eb209ac4b51f4204d2031c1c900c5077e6b390e908b5018e0378062831734fc61d8d3d0806332a037c26704f1018e03180f90b21018e13c800f0b020c540c580631d6e01bc6f1818505e5018e18a818b07b613bc031418b896a0c5c0bdc7330d620b9c0ef406380c62fc2037c0f7001e0f8c18a818b04f20f6c75b8185064a12d403c83170d420084037825502f61364357812f0a1a0c9e02f835e864b0c5475b84b3062e03dc13c83db00790c5e05f8025026b04d4096431587b60c5c18a81010182179218bc00f04f2160418a81010182378c0c281a705e50c561ed80f705350c162be80050a5e0eb42cf804b09710bf668b84fb1a6d0bce6c78743096225fa159c32f068631da158c50b0a1a136488a413584e204d214dccbf1a4e35846a384fb18b907ce7e681f285131bdc106820b193902be05790a2850b10c4357426198b6351465e84fb1a4900ee6a88d3318862fd40a3803a84ab2e045d38b8717721c345cc424b9dba42a409a424382a21dda070c0e112f507ce1d581910a7a0dba031c32717d61cd40a385d3078a018c5f241f18276174a0f6c20d0b0e41020bcc58b09a2058c1f683b70d1a116c72a417381a205e20b1c1730a82058a0c3c2ab055a13b20bdc17b030e127a0b6c0ef02da0eaa0c8c5210a4e0eaa0bcc20d032105b629e837102d905de5a5840702ee05e42b284f9150d078e6f18169206d076e203834b07ee298a0e7c19d137a29bc1a58a5683430f2c030416f82de073c0d0834b07de1a346de89d3221e273a0d0c9e7169606844d741cf82de269c4d1899d0343179c7fd419d96960d2c52f4199820e1cba06aceb901a9063e0a88e1c82f324344c18b4b135e278421989dc82ef24a44a580b1123105be1be8b3482db01ac71f80e482c705cc4d2415b85b20d92073cf19095d03560b484bf0b66122424f40af82ee0c12040cc7f199e039c5f9407599a61c6c642403989be426a008c6f9148d003e008847f001e2c5c008800f08fe0f3c06189b715da0684040400f801e00e4008847f139d003e01c8011001e1aec4d5898d016225fa007c11d002211fc1e783bb001e110a01cc011023a00e403a8e770d7611fc54485a703a22d142b9816280eb004401c8e77023a01d4204856901aa2bdc0ad80ae81ab15241dd834b01aa3b4c57a415b85462d0a01cc01108fe01d408e800f02b600e45a58b530696192c57c403987d211fc1e783bb0ad22f2c01c8225151a07440b68afc80730eec2ab86ef0cee1a2c1798039141d056e0088225002211fc08e800f07d20f3c7018a89049e2d4c2b784f902b505b61da8bc905f9058e57c8b4507ea0bf20adc47f079e099c6b98df3211214aa089c34b220501d60088075023a003c35d847f0226268c4ce8989016225f2089ce770d7611fc0898add14b62b141fa85a706fd044e5648a5f15ca169c0e8815a80eb003c08e83e9002211fc1e78db3076a17ca008c075002226da085c4471f7e38cc142401180ea274403a8011023a042c08983bd0691044e75081131399042e007899f00eb01d458c8011001e01d4566811d021609542a78163162e2c547ae8bd10dc239dc2908a190c721a2c58981cf044223ac76681ed087e0a2458841638a9e2c5c0d085b082170954007811d002201d45668ea11ffa39dc2618579162a2c4c02a834b0da210fc22085990ab22c4203ac01100ea042c0b1816d02dd03561da80d482df37545458b5103a22bec1ed849882db04740b18b510a920eec0b68b471da63fcc5a6416d8afe2f445a6834b07761524518862f0999058e08e8ea11e7a37e473b8b4d12c228c45a380550696048c15184591a460af4690410b802201d408e8f1f0dc21b942f1868b0dc639ac12a854f0216058c0b6816f17a2158c0bc83bb08ee3b8c1f584cd087e0d1421389fe82f32d14517831503c6257a0b7cf1f0dc219dc1798af682db153c2bf8bd116960eec2668a2c82c73a846fc895d145a39dc2b6410b823a1294059c34b09ed01d60078ae3001e047478f86e10cee0bcc5624011802226dc00889d10022003c08e899f0166042c1f483bd00e9042e75a86ed0bc2042c0b18f4f1355042e08989cd0eca042a089c77f135502ce4e9801181662c6400780110166044c58d8f1f0db636f40b6841f14b1044e08e8f1f0db636f4089817902de05b6269816c82df39943ef8ad515a2092c2b2910f0b8e2b4c26a84b312760dd40b7884103863eac1784179823a044c78f86db1b7a14ec08e818f154e2b4c1b183dd0485044e56b854f1e3e044c5938b2b0dc218e412a854f144a073c11081ed02220e12089c1f10b6102ce007811d0226) (q (ReplayFast.packedGroup 6 0x89c3088ccb01360c5e2e68d3a861b04141818ca301a2014c5f7802d1a7e0c1c69e82271996026c1868089043a30ea186c2c3008604dc2f686112042031c6a183870a39089e0798d4880a70be418683111a8234f469f81050606328c068822700a6087439342278cd6087607c8d4880a7010c1658033026e177c330831b00be41141aa80530dd1041669883031946055c675805f08de34341398e01045e34dc10a800310fe07ac63b80bb19961cec299401f80be16fc68683031946007c04d8097199631dc07880bb187634ec0f08008803f0c0c651805f0b7e3434107815919d6041401680d1026e00fc06286130c1a189c3248139043a089c0ca8c7703c202ec05f8ccb003e019469d85dd033e09f461d8f911a7d0c560058157086a156411a430381ee352217ac2e70b7d0b3e0a582c884f7017c09b82b704f617fa037c2cf1a9501066108f9d008212d40374293812e3e4c0f483f880d702840358eff01c90a361498c18847f08e426b41f18136085406241db842a100481340dd85d2037403041839866083c60d4153829e0bd2057c183015d04fe09f862c824f015479a411f83c2000a01dc0e3005500e635d889f08fe237c44980b11189002610680d1200a067c320860b0c42002411f402b896a000c07980f909de07d40e48117023e00ec01c84dd07ba2ebc093824f005500e60e4803909de0c546698d67189234dc0f88d16823f072426d83e7051a42bc23d403b800600ec0fa82530606120201dc003007212d40e4811703ea0c0c0798f2701f200ec0708a93154a05bc26a8f6f068a076c1ee811e8077000c01c830301e63c9c01d8317166a14b452a8153152900ee00180f901e607d41ee81c900723c9c093803b023e249201dc4dd096a045c3bb81db03b211a4195803a862f000c25a81c9022e07d401c830301e63c9c07c83dd062e0c5408f4317826a24ac4908419125d049e09381fb03190c563bb832703b50c1600180f903ea072402481a707ba047c39b402b87ba00aa181c003046202b217ac14d08890bce2a18fec85730ac443e862911510ac62d1888d04da21ca155c14519e90aa65188b5101622a2a144c47f11bd061e84b800280df061c0374271830e0f22055c187015502a60c380a8815f061c0574261830e385a12fc18706b105d60c3817480e3061c03841b1830e06c2051c1870145093e0c3855a8497061c8434249830e4182122c187060507e60c3849e822b129408a41f384fa0aa2007d003001d078e77f800283bf159c2629110838f14a40e341db8d32092a0d5c0d1035506461e581908257139409540538066014a0e7c05f0d3506ae09e86c0832306442a34187830e2f4a0cec2e508e1061e75c83da82ef0e2c201416f9d0a1244747403b807605347e8843682db01641b340bd803202f20b5c2151d65059e30281b882b73ea4304834082a712b428a413f9eca06e2085c543021501d61eb820d00e902a600580a88197032c70540e384c6000a055c537015601c2040c6310d3d01be0108017003e05ac17a406d9a3e17dc6594063861a0d8a020c30d06bd00ee0a98166805700ec6b240038082097c001400f8cf6038c0154003800608d47bb800f008236da007c13f000609dc139823500be055c03183d5001d018e03c806d1c79003e0078041000609cc037813f046a054402f8277097a0c34188808101ea069c001823502be09dc28680410e82000c0618273001e1604020821f080e35f46cc891500c504fe0ad83dd061a000c13b8273046a055c0f1800304ee3e1c2868041027d056e0078041000609cc0ad806f80de058e0778de282b7000c11a815f04ee01041ee830d0a1a04fe3a0800304e601047898d7c81cf04fc164404181e60102031c407169615942e386ef0d1613d471889ae806f37cc01b4041800609cc06181ab0006003c6f180c301f209cc07e827701ee0f8c11a805f026e3ddc0af815102ae0e0c1b280411bde3cac07385a9097e3ae46f990a307aa092400783e5070e056c2ba81f90e2e018c0748d75019e182c6b790731a6d056e0bb85fc81cf000c13982608103371c1ea819080eb0854689406f82d201bc2c6816c80df0ea402581f2807b0a2437b8cab041e3452001c075007a003c13a800300de11fc2e083d91cba14a407380ef048901be03a8590800701d4007816f01de000c23f80e71d91000e061803d04ea000c1ed80ec800700f40b781c5001e000c03783cb0a4501be01e816f00060ecc0bf81bf038a03c407780c304ea01d4007858107aa41d402c847500dd000e01e81bf038a05bc077827500ea000c00785810b420ea404085fd08da056c0ef81630cc63c4a0b7c07501860e740078581007a09d4061817908fe01d46e780e701ea3fe4001817f1fc2061c78c84750e8605ba0c3c075001e00f413a80c302f2373c2938521074e160429285a91ff2000c2de80af037e061c23c40e78322039c3aa40818752012c155847880eb09c41338271001e0f8c01e80030b0203cc07b8dcf0a42149c294824500ea235c70383ac80eb11fc2fe80c30a4a16a47f084bf037e05bc0ce80750652020431b824f08b608840ed89db1ff627ba0cec5fd015e05fc2618e9f0d9e093c0ed81cf1ba60672138c03d04ea03cc130c0c302f30f6c0c6406f82f214e201ec06f007907de0c2839c83570c3c0c6403d807a) (ReplayFast.packedGroup 6 0x1647fc8eff0a45023e04780370e16000c7ea816c811f00dc4168835011e1ecc3858253011e129400c801701ca016401b8365068a1c2c7fc83e309ee004a047c03700b20d94385804b008a000c77d86b503ad00de38580030032005c01b808f04ae154a047c049008a02b413b81a7001a0cfc39b403d808e0124022803d0e4a00b46b3819f1a2d00de385809d01e603ac182863b07d21c2c09480030036012c14b81d7013a00dc091808f0f21048e02487cb031e048c68f40eb81d600dc2d783da81d709d41398049008a011c14d409d8bb200dc38580e3000603ac04e87910f66023e385804704a6023c10f8518806f00dc0bec1e30e150276729870b000603cc0eb4037806e11fc41a4037806e04a43a487c70f460274134887101f605f43f841a9813a21c201bc1f5002e006c02b8ec91fc2099c0e4901312ce308401b418f8e5209bc3c3409d8f461f1c04e886a8317345c1078d528307012c022866720d905f60948749009601242ec905110be20843d182a30a1d04e6022802d0096011c2f78cb68267361c1918d8282472a143c381230e5104ae022802d0096012469083231a45044e2a18fbf0dca178c089881902161f7a089c3bb022619643f241298092011487d4125854a3672075c4db0bb2011402b81c31d8d023e0ec803c80f7111c0ef867d08e5014e20b89f4809f26f42c1404386221cb2018c1d5016d00b60168c41009230cc0238c1b04ee003462781a7067e119a016c02d017a30540238c1b008601240c181a901a230cc09e8684805b00640f08031185200b40c28c4903ce0e8a016c1e1003600c461480430092011c0c18c33027a306c068804b18aa029c5ef802d009e30540d481e70c2231240be800d011e0abc16482c318c24134628403183c200c2027c1e10b71010e0238c1b009631541c58c59070e197a018c0190749008621683391f3100361818ca31a9203cc07c8ccb187634ec04d80211a1a069c0cf8215001a17e430786230b9a403409c8d3118ee33ac0fd801f800621d2006c3031946352407c80f3199634ec00680211a1a00c46a18c3b033e069c1c38067003e40541fe80830e4e2fbc19084af1a8234fc172836520720a8c19a8e9d0e7d00c610a8c3b033e0e1c069838b03e234fc30986110c4e17ec80a804f0e4e04a46a084230579008600683870606328c6a480f31996026c07c8c3b007e007c024802100a600a4081812b020e16dc67582bf006234fc1c58d4300860182029c049003e01840108195001a0c0c6518d4901e6332c07c8c3b007e014c6a1838b1a7e0b6416e82d71a82352c69e8727006640542fc90231a62063c7a440539a9203e400f80f3199630ec17282e105b6350469e8d3f04fa413c141404380ce0b941708d411a7a18cc13e8ec0804300846a180491a9203e461d80f31996007c099842300c212bc17282e11a7e350469e827d050500866a480f3199603e461d80670606328c04d8d3b003e014c30886190b9a34c428b814d025a00841398d370d7e010c11f4053801a0e1c1818ca3071634fc0298d4b1a9203e400f86c705b23504393807a80a70b741428431057500366a480f3199603e461d80670606328c04d8d3b00a6350c02d86110bf600346a087270c66409c80a807f1a7e34340ca8321091a35240798ccb0606328c04d80531a86016c30885fb01f230ec0068d410e4e34ec03390271a1a40540ca80ea820b000c47e40eb9a9601ee80e814d19d500361818ca31a9203cc665809b00a6350c02d86110cae03e461d8067007e007c03d82c105ce0b7c16c8d3d1a7e00cc13e81f3001a108c3888103026101ee6a48d3b01f230ec00f80610d8e34340d3819f0e6d014e1818ca31a9203cc69d80f91876007c02982e505c20b6c0c540538d8e018468681a7033e119a021c0eb17dd007e00f82271995007e1158105003e0c0c65180d10136049408e8387018e185434480431a8601ec10b8d41059a014a021c303024a047400f8043073606ba092c3031946026c10e81251a9106be082821f026e2e9413c818501460aca092c303194604140688387018e184c3138043043e04dc02f80f9072e30ec69d81af1d5e05642df8ceb1a1a067c092421d8606328c04d8105043e04dc10e8d4304f212540d783bb01c6224210ec3031946026c082813700be0f4c2c281af9946034410f8d3b092a40fc2e6406fa12e0f6a00fc21d17de08ac0218105026e30ec1818ca301a2026c00f88130c220c5a00fc30319460344044805f003e350416982cb05a2352c69e8d430b7e343410781af0642140c1cb8d48803f007c69e83071a8d007e00f806e845708ac61d80a70086041409b805f174a0c0c65180d101360c345f7807900460c6c6a08727064a0adc1c380c70c22415416243259a821c9c08283031946034461d821f064212540d7431b86ce0d7c196824e861b04141818ca301a2010c09b805f005a02241868d4106be0c84824903d1a7a17e400f806f17110c36044802d020a0c0c65180d1008604dc18685df0c160c5a186c2cb058b412469e422b8086041410f81371b8210bc5f78d41005a1c8c1818ca31a76125401f80d10136173430986110c9241542f6822b1a7a0b442c290db1a85010e6a3804307b1014e1858d3c8087351c69f8043020a04dc0298bef005a0c0c65180d1061a350439182c50bda)))) (q (q (ReplayFast.packedGroup 6 0x334c0948caf0036321404b80cf016e402c30085f50c2e03e46248d6700ce013413484d6806f03cc0948caf0036321404b80cf003a010c05b86010bea065400a8d6f19a600dc026c08d2029010e0ca801d002a35bc00d8c85025232bc0798cd3005203e40018c4903c2059c80a4041805e3e042f680030c0e414a00ec015076604a4657801b190a007417082db05d235a46b5837706f60104316900d070e0e340948caf176a2ec408e83ed1ace444c34840419afe35bc0948caf00363214067802f0c2235f401482c9059e05246a982771a6d00a60468036803b00546b78129195e006c6428097019e0f341ea83870b0a031c30986110c9200746a980290356345c365800d028e08b200ec129195e006c64280cf005e00fc00e8597001a35fc04982d308c100a60f08129195e006c64280cf005e00fc6a98e9f021a003404981470bda41541698d69005235fa00ac2e507aa359c2c282e5002e004c09b8129195e006c64280cf1aa60054106903e8067334c00d8c85176e01040c6401b828a04a4657809b003635bc0518033009a40e41728123002603140218278809b006c6b780a3025232bc6ba90211afa35ac16c82bd0656381c1af84b300c1010e00d8d6f025232bc172809d0d96062a019c033008635d2019c077025232bc04d801b1ade019c019804d0112022c5fb8d37007a01fc6b482df0616064c40d8023082e0a6203fc01b1ade00f46bf86130c9218340948caf00fe345c0488d6b05b200746a9820f05fd024621280ea80ff006c6b78129195e00fc5db86cb029e0b646b5827d01d617742118103025e06940d18245036100ce0338129195e034c30885fb0c1a026c00d8d6f007e40540ca807f1a6e00f46bf901d19ea055400b82df05b235a46b5803304fa03ac07385dd0846345c081812e80ff04a465780d30bf6006c6b7803f056a345c17a8d7f05aa052480e9017102633d46b4811b17ed01966bf8e091a2d006e00d804381460c4c6bc401b80ee35d41688129195e00fc00d80d300862fdc209860b0bea073433880910256334c032809b01462ed403f863300b603141908d6b0712140c09c811d028635a2021c01b1af235d41688129195e034c0958cd30136028c01f8bb5008635a401980c31892019c04681770852177c2f48d6b0c2217d4338805b018a01fc1c48139023a050e6bf834b0776359c228844f042610141c94139825232bc16e846d041216fc0ae82fd1aa5030e07c8d7c803735e46ba812b19a604a4657813700362fdc0218d69028635fc2368d6b02ee01de6be803781f2312200dc13700360bec6b480c3004e00dc0fd82ab1afd006e09b8129195e35d4069812b19a6026c6be80f91ace312403b8d5303da08346bf864308da006a03bc277001a066c0a0807719ea07ec001412b81e635f2051cd7d025635ac1d08bb7014504ae094812b05420bac09c41459f12334a0a1c149028a34dc0bf8cf4827335e4099cddf07b504ae6be8bb70732028a094c0f71af90106020871a804f354c0a1802719e904966f983de8247034400b8d5302ae048a013cd53176e04f40a3814b1a2e34dc6bf8175004e3e3a091c1511a2e017c00e800d045e000c6b3819710ea120c10c4113858e0b346b582811ad104360aa801682130c441ec40eba0423e7c1c5831c80930a0481483091ee210c4086828703f100a61708047209a0564014810900921c647e240e59476094c4f94063815e0cc403140dd919e237c08e856909b6186c21f83bb073d003e0ee800e817b07040b290f6809f106c02785508167186c1739094815b02cc05680bd15f6299c5808d7907b602f60c388c48167038c46240ad9dfe000c462400980120372007c009001d0276004819c811f002411b407380120682030c00903950166004846a80af002425c405580120fea025c009087101260048334808f002418c40458012129a01ec00900e500de0048de0805b002423c401d801211c200cc00905e1005e00480608027096c004c70b0006425c00c811d002e0114025808f00120cec00c801300aa00b4410801d0fe100b62ec80450096023c004833b0032044c0168f3d103900b6022804b011e002419d80190bb2044c00c8055008a012c04780090676007479e87ea803b0024047804b008a011c1a581250519005e022804b011e002419d803700ad00263858003212e1c2c0be8003011e00dc024804700b2004c2ec83e7001209cc11882771d9600743c8800d0e2e05ac066400987b60022009c037105a05f40248045013a06a40098277034e003419f874d05221d12009c09d0e16006400984a5005a00f400b82530165027638580030032004c1188835094a00b401e82531f8613dc36d834b0daa36f428487f2807b05f438580190026023c02480470f0e02743d6402d801205f4047804b008a060c1ee82ef0bae0cf426187b30e160064024804504a63f0c01e86db04ea36f40068535067e1d32004c0450e1600b400181e10092011c6c68d27197e00246b0409d86960ffa02bc6730fd10076022870b005a023c01b804b10ca1f043f482531ade006e1918d6a80331c2c001800b1d921c2c02b83e5000603cc047804500961d1c00c8f37000a02f40bc4019808a00b4047804b002e04ac09c8133042a1e4200bc0370032005c00d801d0fe2157c3f982910fd5015e385800300ae) (q (ReplayFast.packedGroup 6 0x75c003827304ca00142c080e108b600340408c5f19c200c42e98291123d001e07a800100ba069c01980f7000e016c43a8003002a402410382730409001e07a800100ba069c01980ef01ee402402d88750006075c4928063000e0b8c6648185047234d2003c875201207dc492800704723382003c08b000d018e60f8bdd04720614622405d80ba098c07b805d04e6012c06080631bfe1d0a031c00101ea03dc019805d04e60304031806589ca3d22031c04b0006053443a806303360a3a031cc3d182207a4612405d80ba0004030812d02a20042030c14d0332062202ec0f501f9016e1768c2f032e30da02ac5651dce0fb41f7829107820f0c37540539106161433c8251113d014620b80551dc901360d3809510e9012e0018882809304fc08f86a68087051c0b9401b803605a40218247206e44248018eff002210d414a80128087378c00d8169206e00440ab8eff0469006e0b4871900363942020c1ff020e0c546ff9007087500fe03580ba807b09ac0e98571060100b612c80108053098c013c231002100960b783f08043169c1ab401d800205ea00dc5ad01a9005629b80a8802309e4000c0011cee09d4004801b04ee06cc07d8581008e047401280030016009c0e49097002a007452380111486288c50482a300f500761298a8513da042c4fb4001804a000c77f9097004a000c0f0802104ea002400d827701ca06fc0e281c9005a054c160801d04a600044fe401d8f421e745238e851aae32cc68f80d1027a407c1a98d87007a012c021801d00290006004800b0366094c49289f709aa000400a802904023b0c08889f50722152c21f84c90a0a166a000c7850f020174000843f00a5009600d8892804306fc01080f702c6006c44d82b11b1d0086001800b01de09d404f81330319006e13a82770036009400181bf02a6027c0104037924a094c07040319ac6082c694402f8c4a363a012c01b04ea09dc01280ef017600fc01040258082006c13a873b004a09dc0df802f02a600da012c01b04ee030405f8021004a00c2021c03d0096167a020ce77003609d413b8581201200840a781310e0237fc0128708804301d4036401b804209d413b80090036010403a80ef008603a4662820b199d010e13b801b008201d40778de30085011e78680f31eb5010e00d81bf10ea09a444f4041803609d42298041008e38fc02181bf005f21d42d1802e808f043c018404184ea09dc001803f837e054a00dc01b01e6363a00dc03f004209d400482771aae079c00d8cd7013202d430085f50c2e00cc659821104fe0e1c0218d8f001203e4627806701be08ec02040439cee06fc6fd4041824206cc1f48321010606542e78153111500fe13b803780da00ce07b8d8e806306fc34c40278af2009c2894029838e14a42988027808e166a010c021191609dc1058c7e804331c4010827504ee00a40138c8a80531b2c0a780f70006054c10184850a6e14c429e80a9055a073c1d34027804e00a2017c269115100a613a8009004203bc632823904ee31fc2298247014a31bc0f28880804f06fc0a640219916318c13b8346803b355c6c585871b21006e66b80e919150056525825313f1000622484c709521594780851f0722017417986e30dc21b6c16681410d3a1a2c6de81150a0e38b404980d903ca00041378410800b001479b4009800e2edc0618c49011a02240458d6f17ee34dc6be8d79015e13fc0314007800e354c00a80091aea00841da8d7d018631240948caf0036321404b8277001a03cc02d8cd31ace1844033819b21cd001e00d80090042437400a8d75076a001c6b782d1025232bc6428097019e00bc01f821f004e00742ef4021825232bc00d8c85012e033c01480091aea04a46578031071635ac1c380071ade35f4168801b190a033c017803f176e181c2f680331aa60a4c09e8147029633d468b8d371afe041c21882850042060419b81a303f100ce0948caf007e006c642802f019e00246ba80071ade0b4430385ed00620e2c6b5838704ee00340a4813b00c900c60048d75025232bc00d8c85012e00c400e8600806304a4657801b190a033c04b8029816e047c05c401d8c16016a003cd7d002a001c014801d1ad60b640048d75025232bc00d8c85019e00fc1af82f900620e1c1dc85031ad209ec00b4031805204a4657801b190a1a9c00e8d6b05b203cc019401d800e00246ba8129195e006c6428097019e00fc1638d7d0052010400e8d69006200dc17c811f02b500de0158362806300246ba8129195e0e2c163801b190a025c06780d71f4e00c417c844b215e35fa014c345001235d400d8c8521ba0de46bc8307024a0a7a003c0c3189200246ba8129195e006c6428321006e00a40038d6a806f00246ba82c71ad600a61958d7c803b0b7c09b8016802b00541c3811c802b23640048d75025232bc00d8c85012e005440488d9002a00246ba8129195e006c6428097047900560048d75025232bc00d8c85012e033c02882d1059a0b5416381131ade35a46bf8d6b011e354c00a80c90c2618343248603003a3a7c0dc83bf045100767e286b9060e03b200ac129195e2edc10780491a2d00266be80f319a600dc00e80151ade04a4657801b190a033c01f8043031a1c6c08480291ad203e400182cb1892359c0f0800900ce076c0dc8d7f1a2e181c04381ac8087) (ReplayFast.packedGroup 6 0x158437285e30d9a295a006c0270836158437285e306960fba005c0270006002c07180f301ee03e40048f27083600040068007004600c400882c1043e00cc0218011043e029c79380fd00a200940328cd71b1600dc65981b5036e036c1e183bb00c63afa019c033008703f4021404180761c6201bc03706c20102019c5610a860a4412986e1006601247bf40278076009c001402f801e00bc0184045800e006c022405b805202ac03880a10405014e029805b00be012c05680b1003e12ec2158a2b0afe138436486e105ee011202fc04b094602b202dc04b015a02c477980ad009626f402986591455014e00f80688097016c07d8ae10b022c5c08e877f015901262b290c28077098c12c80298006012c0228067049a160401488e300c2153c2c782a6805301142c0824d00a621d488d889f005200ec039806b063e048402f86e10db618e431e8dbd0092226c2ab88968093153c0e886df120202c42b58221043601240f7405f80763c740354053913e065415c86b31ce61b9c37a80530076227c0ca82b90d6639cc37a807b220a05c201dc03b0089014e26780531fee017a033c0090006012c44f825100c100ee2be8066801f00ec007406780ce003a041c0b3001d00ae015800e81030724007401d803a003a03fd0f5001d01f6729800e80f3187c007405980b2003a010c021001d015e02b800e80ef088c0074075849e003a039d0ef001d01be12e800e80db0924007405d8d46003a027ce67001d01363dd800e808f3adc007403d89b6003a01cc4b5001d00d6259800e805f0d74007402d8a16003a00fcff11bee00b477f801e805b06547a88e771bc638ac00080768037096400d40218966097a007c0ad0042003c5a58a2d005e078c46e4021804200e40168eff150e094c46e402d80062372010c8dd004200e47a786db1b7a000c0168a2d1c9a2572016c0211e4228b401680388043041401c8eff154223f401086e106d100860038b2706d6098c77f8aa1007223f41298bb10a9a00845244033887e112485b400f8caa003c2bc8f331bee3cf473b800108b2000c07c804c805b00f45434023800e003a00dc001003603cc6f1400f80320114007802c8033003c00182630021004e3398012801f003c1728017046600d4007c007001e0f3a009c0950269003e02380010026013c13981bd008a0b840ee9003001e008c00c803300f219bc02e4019803200547da405d915e2ac402e88b3051602b2023c3cf009e09cc0238044809f08c40014045919e00a6014804511c500a60308893009e227c28080291105013e46c856f113e01b443a826d09aa38b437985e3070e013c1f6406d808a01ac44f806d00fa220c13180fd01f2363a036c58f008b227c030804500da15e46fb887511ba0e1c25281271106102c449406d80fe237a022c4db00da01841c3889f01ba09341288011110602cc022406d8af2019e0308ea1113e019c43a82b900520dcc441406780ce233c03680570fb101b626f81c9090e43b4231846508ae42ac1258075050e0e04009807321aa0e5407f825480cf3a84036806711e2227c7808ea100de1b82033cea11136072444f8559037611741c788750b361f6447b821f00ce07f2036c3871d42227c040806d0dda19342f08f01145206ec22e887505721f647a9888280db3ad442a888f00da21d2040c1c90a02220c79981bd079901fe32780ac80fb01f4376825108fa39a46e64043800601fc02180e31dfe020c492407f80b601fc0f18b350006098c07d80810107094c0044081894a297c1a583ef0d261a3c34e85e10bd63c0454b407f80063bfc22d8b5300b6129425089f90a2229c203dc51b120101a603480ac80ef03c404a407589be12d40b290ab04e202f2037c89b03a623341b580530a9a18e403780211cb20fcc47b88f108aa427c2ac81110b36087c20e87d9110501be029857b11ee226c0e98e5880db0724042824108ae0f42005c00b0b2101ae005829c80d3002c154406780161872032c00b01c10096005802480c7002c40f40618016238202fc00b1131017600588b080b7002c5a8405580162a2a029c00b1205010e00589768083002c552403980162d3201bc00b153100ce00583dc80630114008402f950e02c4056401587b6002e84b80030016005411284f2802b089400a802f1519005600a802fa12e000c01c401588fe1274056400b830e0a22003c0070022002c0038001002a00bc0018fa5009900be00485811dfe425c07e802f012a00dc026402f80c2090a00ac161000e1604005801500be01bc11a401581f200240008017008a055c001801b0312370403486bf02ca130400a85c30e06014c30e401582be055c000801b03120e0c15c83b118420332005c007000a002c07c80110322004a005c57d000e00240008011046208cc001804b00e60134020830f17aa340c13081eb192d001e00380f901e6038c139800504ce0054000804d1bfe002a00ac001000e03e4071826700ca0004006887507b636340cd8c5c801700041ed84e920b6191a003c267000209cc00280e311b216040068387075e33046c78d63005e010c0a3800711361bfc44c854900a9001e10680d10195001600380f5000201740d3803301de03dc02d88750006002c0eb8005002208c42c08dcf006e0022002c0ef01ea000402e81a701ee00cc02d88750006))) (q (ReplayFast.packedGroup 3 0xec02e807f0b66126c00681fb00b5000e118800a80030024007803b00f2000c000802b0009000600480010232016403b800f000e01b400a80231b6d001e2d68029091e00040048119000d003e000801b001b00a408c80090926001e0418016800300540068001000e36dc00783e9000200242d5803d002201d42458020801f0024026800e800b00146e08100801b00346db800900de007c011c00707d1007e004803500230024071803d0002000c017802c801b001c006816120120402006c009001d002e02b859e8013038c00580270096002400580fb004e002c00f800d00a60152006c253001a009c005801f0836) (q (ReplayFast.packedGroup 1 0x1f404080470076045c003803f023204b402c801d0025001e01d8009000a00d40408001008216cc24d800d014201c2002c0090052020400091090072) (ReplayFast.packedGroup 0 0x1140f1800101e200240798005009e00d401480190006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21689 : (runProg 6 (evenMask 217) (s21689,get4 s21689 0) p21689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h80 h86 h91 h95 h96 h106 h109 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u16 := (R u80 Z758 80)
  have u76 := (R u96 (R u80 (R u79 Z790 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21689 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4572 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1336,(R (R Z5454 u91 91) u106 106),Z1336,Z1336⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩,⟨⟨(R Z306 u15 15),(R Z4785 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u65 Z1689 65),(R (R (R Z5559 u45 45) u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),Z7131,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4902 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1950 u46 46),(R (R Z5772 u106 106) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2901,(R (R Z7561 u46 46) u47 47),Z2901,Z2901⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u86 Z1115 86),(R (R Z5320 u91 91) u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2159 u46 46),(R Z6156 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3037 121),(R (R Z7772 u46 46) u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1398,(R Z5478 u91 91),Z1398,Z1398⟩,⟨Z2611,(R (R Z6931 u64 64) u128 128),Z2611,Z2611⟩,Z3498⟩,⟨⟨(R u65 Z418 65),(R (R Z4819 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2753,(R (R Z7226 u64 64) u128 128),Z2753,Z2753⟩,Z3782⟩,⟨⟨Z917,Z5223,Z917,Z917⟩,⟨Z1977,(R Z5800 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2930 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4190⟩,⟨⟨Z1151,Z5369,Z1151,Z1151⟩,⟨Z2232,(R Z6480 u46 46),Z2232,Z2232⟩,⟨(R Z3104 u128 128),(R Z7824 u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩,(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4663 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1473,(R Z5499 u91 91),Z1473,Z1473⟩,⟨Z2667,(R (R Z6991 u64 64) u128 128),Z2667,Z2667⟩,Z3581⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4858 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3835⟩,⟨⟨(R u4 Z982 4),Z5267,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2028,(R (R Z5827 u45 45) u109 109),Z2028,Z2028⟩,⟨Z2946,(R (R Z7677 u64 64) u128 128),Z2946,Z2946⟩,Z4238⟩,⟨⟨(R u86 Z1212 86),Z5387,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2259,(R (R Z6652 u64 64) u128 128),Z2259,Z2259⟩,(R Z3207 u128 128),Z4408⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),Z4713,(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨(R u86 Z1535 86),Z5540,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2707,(R (R Z7036 u64 64) u128 128),Z2707,Z2707⟩,Z3642⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u68 Z1859 68),(R (R Z5729 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3876⟩,⟨⟨Z1023,(R (R Z5290 u45 45) u109 109),Z1023,Z1023⟩,⟨(R Z2079 u72 72),(R Z5852 u112 112),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u121 Z2981 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4281 u45 45) u109 109)⟩,⟨⟨Z1288,Z5408,Z1288,Z1288⟩,⟨Z2444,Z6734,Z2444,Z2444⟩,Z3331,(R Z4526 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4579 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1340,(R Z5462 u91 91),Z1340,Z1340⟩,⟨Z2581,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3420⟩,⟨⟨(R u4 Z335 4),(R Z4796 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1706,(R (R Z5563 u45 45) u109 109),Z1706,Z1706⟩,⟨(R u117 Z2740 117),(R (R Z7141 u46 46) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3732⟩,⟨⟨(R u65 Z843 65),(R (R Z5200 u45 45) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,(R Z5785 u106 106),Z1962,Z1962⟩,⟨Z2908,(R Z7574 u46 46),Z2908,Z2908⟩,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u86 Z1123 86),Z5329,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2193,(R (R Z6232 u64 64) u128 128),Z2193,Z2193⟩,⟨(R Z3073 u64 64),(R Z7789 u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4632 u45 45) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1418,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1418,Z1418⟩,⟨Z2635,(R (R Z6958 u64 64) u128 128),Z2635,Z2635⟩,Z3539⟩,⟨⟨(R u65 Z428 65),(R Z4825 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1789,(R (R (R Z5664 u45 45) u106 106) u109 109),Z1789,Z1789⟩,⟨(R u53 Z2758 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩,⟨⟨Z942,Z5231,Z942,Z942⟩,⟨Z2007,Z5814,Z2007,Z2007⟩,⟨(R u121 Z2934 121),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4200⟩,⟨⟨(R Z1177 u95 95),(R Z5373 u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2237,(R (R Z6530 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4674,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1498,(R Z5505 u91 91),Z1498,Z1498⟩,⟨Z2677,(R (R Z7000 u64 64) u128 128),Z2677,Z2677⟩,Z3586⟩,⟨⟨Z517,(R (R Z4865 u78 78) u106 106),Z517,Z517⟩,⟨(R u4 Z1828 4),(R Z5714 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),(R Z7340 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3854⟩,⟨⟨(R u4 Z989 4),(R Z5272 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2033,(R (R Z5831 u45 45) u109 109),Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4248⟩,⟨⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5391 u45 45) u109 109),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2267,(R Z6677 u47 47),Z2267,Z2267⟩,(R Z3233 u64 64),Z4418⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4722,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1564,(R (R Z5544 u106 106) u112 112),Z1564,Z1564⟩,⟨Z2714,Z7089,Z2714,Z2714⟩,Z3677⟩,⟨⟨Z658,(R (R Z4887 u78 78) u112 112),Z658,Z658⟩,⟨(R u68 Z1864 68),Z5748,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2847 117),(R Z7509 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3880⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z5294 u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u57 Z3002 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4286 u112 112)⟩,⟨⟨Z1302,Z5417,Z1302,Z1302⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6814 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3352,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4588 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1351,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1351,Z1351⟩,⟨Z2585,(R Z6898 u47 47),Z2585,Z2585⟩,Z3427⟩,⟨⟨(R u4 Z347 4),(R (R Z4804 u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1735,(R Z5568 u112 112),Z1735,Z1735⟩,⟨(R u117 Z2744 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3760⟩,⟨⟨Z864,Z5207,Z864,Z864⟩,⟨Z1968,(R (R Z5790 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u57 Z2914 57),Z7582,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u86 Z1127 86),Z5336,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2213,(R Z6282 u47 47),Z2213,Z2213⟩,⟨(R Z3078 u64 64),(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R (R Z4340 u45 45) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4641 u45 45) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1433 96),(R (R (R Z5486 u45 45) u91 91) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2649,Z6969,Z2649,Z2649⟩,Z3548⟩,⟨⟨Z447,(R Z4847 u78 78),Z447,Z447⟩,⟨Z1803,(R (R Z5672 u45 45) u109 109),Z1803,Z1803⟩,⟨(R u117 Z2781 117),(R Z7259 u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3806⟩,⟨⟨(R Z967 u91 91),Z5247,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2011,(R (R (R Z5818 u45 45) u109 109) u112 112),Z2011,Z2011⟩,⟨(R u121 Z2938 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4216 u106 106)⟩,⟨⟨(R Z1181 u95 95),(R Z5379 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2241,(R (R Z6565 u64 64) u128 128),Z2241,Z2241⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R (R Z4390 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4686,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨Z2692,(R (R Z7015 u64 64) u128 128),Z2692,Z2692⟩,Z3594⟩,⟨⟨(R u4 Z554 4),(R (R Z4869 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1836 4),Z5720,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),(R Z7358 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3861⟩,⟨⟨(R u68 Z1004 68),(R Z5276 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2047,(R (R Z5835 u45 45) u109 109),Z2047,Z2047⟩,⟨(R u57 Z2954 57),(R Z7693 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4254 u91 91)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5395 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6688 u64 64) u128 128),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R Z3258 u128 128),Z4490⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4732,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1643 96),(R Z5548 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2718,(R (R Z7106 u64 64) u128 128),Z2718,Z2718⟩,Z3706⟩,⟨⟨(R u80 (R u79 Z733 79) 80),(R Z4893 u78 78),(R u80 (R u79 Z733 79) 80),(R u80 (R u79 Z733 79) 80)⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5761 u45 45) u106 106) u109 109) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2875,(R (R Z7521 u64 64) u128 128),Z2875,Z2875⟩,Z3884⟩,⟨⟨(R u117 Z1067 117),Z5306,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z5871,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),(R Z7759 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4294⟩,⟨⟨Z1312,(R Z5422 u91 91),Z1312,Z1312⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6835 u46 46),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3359,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1364,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1364,Z1364⟩,⟨Z2607,(R Z6914 u47 47),Z2607,Z2607⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R (R Z4811 u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1761,Z5575,Z1761,Z1761⟩,⟨(R u117 Z2749 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩,⟨⟨(R u86 Z901 86),(R Z5218 u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1973,(R (R Z5794 u45 45) u109 109),Z1973,Z1973⟩,⟨(R u57 Z2921 57),(R Z7598 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4038 u78 78)⟩,⟨⟨Z1135,(R (R Z5355 u45 45) u109 109),Z1135,Z1135⟩,⟨Z2221,(R Z6388 u46 46),Z2221,Z2221⟩,⟨(R Z3099 u128 128),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4648 u45 45) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1450,(R (R Z5490 u91 91) u112 112),Z1450,Z1450⟩,⟨Z2661,Z6980,Z2661,Z2661⟩,Z3566⟩,⟨⟨Z464,(R Z4853 u78 78),Z464,Z464⟩,⟨Z1814,(R Z5687 u112 112),Z1814,Z1814⟩,⟨(R u117 Z2785 117),(R Z7280 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3828⟩,⟨⟨(R u4 Z973 4),(R Z5258 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2020,(R (R (R Z5822 u45 45) u109 109) u112 112),Z2020,Z2020⟩,⟨(R u121 Z2942 121),(R (R Z7656 u46 46) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4228 u112 112)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R Z5383 u112 112),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2247,(R (R Z6588 u46 46) u95 95),Z2247,Z2247⟩,⟨(R Z3183 u46 46),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4694,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5533,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2698,(R (R Z7030 u64 64) u128 128),Z2698,Z2698⟩,Z3632⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4876 u45 45) u78 78) u109 109) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1851 68),(R (R (R Z5725 u45 45) u109 109) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2833 117),(R Z7384 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3868⟩,⟨⟨(R u68 Z1012 68),Z5283,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2059,(R Z5842 u112 112),Z2059,Z2059⟩,⟨(R u121 Z2974 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4270⟩,⟨⟨(R u121 Z1270 121),(R Z5401 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R Z6710 u64 64) u128 128),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112)⟩,(R Z3263 u95 95),Z4506⟩⟩,⟨⟨⟨(R (R Z276 u72 72) u78 78),(R Z4781 u78 78),(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5552 u112 112),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u53 Z2725 53),Z7122,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3712⟩,⟨⟨(R u80 (R u79 Z740 79) 80),(R Z4898 u78 78),(R u80 (R u79 Z740 79) 80),(R u80 (R u79 Z740 79) 80)⟩,⟨Z1924,(R (R (R Z5765 u45 45) u106 106) u109 109),Z1924,Z1924⟩,⟨(R Z2883 u64 64),(R (R (R Z7538 u64 64) u95 95) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3963⟩,⟨⟨(R u86 Z1108 86),Z5311,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2151,(R (R Z6026 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u121 Z3026 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z4305⟩,⟨⟨Z1326,(R Z5428 u91 91),Z1326,Z1326⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6852 u46 46) u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3385,(R Z4566 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4574 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1337,(R Z5455 u91 91),Z1337,Z1337⟩,⟨Z2560,(R (R Z6873 u64 64) u128 128),Z2560,Z2560⟩,Z3413⟩,⟨⟨(R Z307 u15 15),(R (R (R Z4791 u45 45) u78 78) u109 109),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z5560 u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2737 117),Z7135,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3722⟩,⟨⟨Z811,(R Z4903 u78 78),Z811,Z811⟩,⟨Z1954,(R (R Z5773 u106 106) u112 112),Z1954,Z1954⟩,⟨Z2904,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2904,Z2904⟩,(R Z3993 u78 78)⟩,⟨⟨(R u86 Z1118 86),(R Z5323 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2161 u46 46),(R Z6158 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3039 121),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4624 u45 45) u109 109) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1403,(R Z5479 u91 91),Z1403,Z1403⟩,⟨Z2613,Z6953,Z2613,Z2613⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R Z4822 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1782,Z5585,Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩,⟨⟨Z935,Z5224,Z935,Z935⟩,⟨Z1984,(R Z5801 u112 112),Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4194 u91 91)⟩,⟨⟨Z1156,Z5370,Z1156,Z1156⟩,⟨Z2233,(R (R Z6490 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4665 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1495 u95 95),(R Z5501 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2668,(R Z6997 u46 46),Z2668,Z2668⟩,Z3582⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R (R Z4859 u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R u4 Z1822 4),(R Z5708 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R (R Z7292 u64 64) u128 128),Z2806,Z2806⟩,Z3837⟩,⟨⟨(R u4 Z984 4),(R Z5268 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2029,(R (R Z5828 u45 45) u109 109),Z2029,Z2029⟩,⟨(R u57 Z2947 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4242⟩,⟨⟨(R u96 Z1217 96),Z5388,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2261,Z6666,Z2261,Z2261⟩,(R Z3208 u128 128),Z4410⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4714,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5541,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2709,(R (R Z7052 u64 64) u128 128),Z2709,Z2709⟩,Z3644⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4882 u45 45) u78 78) u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u68 Z1860 68),(R (R Z5730 u45 45) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2844 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3877⟩,⟨⟨(R u53 Z1038 53),(R (R Z5291 u45 45) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2080 u72 72) u112 112),Z5856,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨Z2999,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2999,Z2999⟩,(R (R Z4282 u45 45) u109 109)⟩,⟨⟨Z1291,Z5411,Z1291,Z1291⟩,⟨(R u79 Z2445 79),(R Z6744 u46 46),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3337,(R Z4528 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4582 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1346,(R Z5463 u91 91),Z1346,Z1346⟩,⟨Z2582,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2582,Z2582⟩,Z3422⟩,⟨⟨(R u4 Z340 4),(R Z4798 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1712,(R (R Z5564 u45 45) u109 109),Z1712,Z1712⟩,⟨(R u117 Z2741 117),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩,⟨⟨(R u65 Z845 65),(R Z5201 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,(R Z5787 u106 106),Z1963,Z1963⟩,⟨(R Z2909 u128 128),(R Z7575 u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R (R (R Z4020 u45 45) u78 78) u109 109)⟩,⟨⟨(R u86 Z1124 86),(R Z5330 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,⟨(R Z3074 u64 64),(R (R (R Z7790 u64 64) u95 95) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4634 u45 45) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1419 u32 32),(R (R (R Z5483 u45 45) u91 91) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2639,Z6965,Z2639,Z2639⟩,Z3540⟩,⟨⟨(R u65 Z430 65),(R Z4838 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1796,(R (R Z5665 u106 106) u112 112),Z1796,Z1796⟩,⟨(R u53 Z2759 53),(R Z7248 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3793⟩,⟨⟨Z956,Z5232,Z956,Z956⟩,⟨Z2008,Z5815,Z2008,Z2008⟩,⟨(R u121 Z2935 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4206⟩,⟨⟨Z1178,(R (R (R Z5374 u45 45) u106 106) u109 109),Z1178,Z1178⟩,⟨Z2238,(R (R Z6532 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4378⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4678,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1499 u95 95),(R Z5506 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2681,(R (R Z7005 u46 46) u95 95),Z2681,Z2681⟩,Z3589⟩,⟨⟨(R Z518 u15 15),(R (R Z4866 u78 78) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u4 Z1831 4),(R Z5716 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3858⟩,⟨⟨(R u4 Z990 4),(R Z5273 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2038,(R (R Z5832 u45 45) u109 109),Z2038,Z2038⟩,⟨(R u57 Z2951 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4250⟩,⟨⟨(R u96 Z1226 96),(R (R Z5392 u45 45) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2276,(R Z6679 u47 47),Z2276,Z2276⟩,(R (R Z3234 u47 47) u64 64),Z4420⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4724,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1566,(R Z5545 u106 106),Z1566,Z1566⟩,⟨Z2715,(R Z7091 u46 46),Z2715,Z2715⟩,Z3684⟩,⟨⟨Z660,(R Z4889 u78 78),Z660,Z660⟩,⟨Z1871,Z5751,Z1871,Z1871⟩,⟨(R u117 Z2848 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3881⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5297 u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u57 Z2086 57),Z5865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3003 57),(R (R Z7753 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4289⟩,⟨⟨Z1305,(R Z5419 u91 91),Z1305,Z1305⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6825 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3353,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4595 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1353,(R (R Z5468 u91 91) u106 106),Z1353,Z1353⟩,⟨Z2598,Z6899,Z2598,Z2598⟩,Z3428⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1736,(R Z5570 u112 112),Z1736,Z1736⟩,⟨(R u117 Z2745 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3761⟩,⟨⟨(R Z885 u22 22),(R Z5211 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1970,(R (R Z5791 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u57 Z2917 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4028 u78 78)⟩,⟨⟨(R u86 Z1128 86),Z5338,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2215 u47 47),Z6286,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3086,(R (R Z7807 u64 64) u128 128),Z3086,Z3086⟩,(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4642 u45 45) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2658,(R (R Z6970 u64 64) u128 128),Z2658,Z2658⟩,Z3550⟩,⟨⟨Z459,(R Z4848 u78 78),Z459,Z459⟩,⟨Z1805,(R (R Z5683 u45 45) u109 109),Z1805,Z1805⟩,⟨(R u117 Z2782 117),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3823⟩,⟨⟨(R Z968 u91 91),(R Z5248 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2012,(R (R (R Z5819 u45 45) u109 109) u112 112),Z2012,Z2012⟩,⟨(R u121 Z2939 121),(R Z7648 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4220⟩,⟨⟨Z1182,(R Z5380 u106 106),Z1182,Z1182⟩,⟨Z2242,(R (R Z6566 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3180 u64 64),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4392 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4690,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1510,(R (R Z5524 u45 45) u109 109),Z1510,Z1510⟩,⟨Z2693,(R Z7018 u46 46),Z2693,Z2693⟩,Z3596⟩,⟨⟨(R u4 Z555 4),(R Z4870 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1837 4),Z5721,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3863⟩,⟨⟨(R u68 Z1006 68),(R (R Z5277 u45 45) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2050,(R (R Z5836 u45 45) u109 109),Z2050,Z2050⟩,⟨(R u57 Z2955 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4257⟩,⟨⟨(R u57 Z1248 57),(R (R Z5396 u45 45) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R (R Z3259 u95 95) u128 128),Z4494⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4769 u78 78) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5549 u106 106),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u53 Z2721 53),(R Z7114 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3707⟩,⟨⟨(R u80 (R u79 Z735 79) 80),(R Z4894 u78 78),(R u80 (R u79 Z735 79) 80),(R u80 (R u79 Z735 79) 80)⟩,⟨(R u117 Z1907 117),(R (R (R Z5762 u45 45) u106 106) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2878,Z7525,Z2878,Z2878⟩,Z3885⟩,⟨⟨(R u117 Z1069 117),Z5308,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2138,Z5966,Z2138,Z2138⟩,⟨(R u57 Z3013 57),(R Z7760 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4298⟩,⟨⟨Z1313,(R (R Z5424 u91 91) u112 112),Z1313,Z1313⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3373,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4611,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1365,(R (R Z5474 u91 91) u112 112),Z1365,Z1365⟩,⟨Z2608,(R (R Z6916 u64 64) u128 128),Z2608,Z2608⟩,Z3489⟩,⟨⟨(R u1 Z398 1),(R (R Z4812 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1762 u106 106),Z5576,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2750 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩,⟨⟨(R u86 Z903 86),(R Z5219 u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1974,(R (R Z5795 u45 45) u109 109),Z1974,Z1974⟩,⟨(R u57 Z2922 57),(R Z7599 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4042 u78 78)⟩,⟨⟨Z1137,Z5362,Z1137,Z1137⟩,⟨Z2223,(R (R Z6446 u64 64) u128 128),Z2223,Z2223⟩,⟨(R Z3100 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4650 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1455,(R (R Z5492 u91 91) u112 112),Z1455,Z1455⟩,⟨Z2663,(R (R Z6981 u64 64) u128 128),Z2663,Z2663⟩,Z3570⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4854 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1815,(R Z5689 u112 112),Z1815,Z1815⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7282 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3829⟩,⟨⟨(R u4 Z976 4),Z5259,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2025,(R (R Z5823 u45 45) u109 109),Z2025,Z2025⟩,⟨(R u121 Z2943 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4230⟩,⟨⟨(R Z1207 u32 32),Z5384,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2248,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2248,Z2248⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩,Z4402⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4698,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1530 96),(R (R Z5534 u45 45) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2699,(R (R Z7031 u46 46) u47 47),Z2699,Z2699⟩,Z3633⟩,⟨⟨Z605,(R (R (R Z4877 u45 45) u78 78) u109 109),Z605,Z605⟩,⟨(R u68 Z1853 68),(R (R Z5726 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2834 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3873⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5285 u45 45) u109 109) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2062,(R Z5848 u112 112),Z2062,Z2062⟩,⟨(R u121 Z2976 121),(R Z7719 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4274 u106 106)⟩,⟨⟨(R u121 Z1279 121),Z5403,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R Z6727 u46 46),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112)⟩,Z3317,Z4510⟩⟩,⟨⟨⟨Z281,(R Z4782 u78 78),Z281,Z281⟩,⟨Z1659,Z5555,Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R Z7124 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3713⟩,⟨⟨(R u79 Z744 79),(R Z4899 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1937,(R (R (R Z5766 u45 45) u106 106) u109 109),Z1937,Z1937⟩,⟨(R Z2884 u64 64),Z7544,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u86 Z1110 86),Z5312,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2156,(R (R Z6098 u64 64) u128 128),Z2156,Z2156⟩,⟨(R u121 Z3027 121),(R Z7766 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩,Z4306⟩,⟨⟨Z1328,(R Z5429 u91 91),Z1328,Z1328⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3386,(R Z4567 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4576 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1338,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1338,Z1338⟩,⟨Z2574,(R (R Z6878 u46 46) u47 47),Z2574,Z2574⟩,Z3415⟩,⟨⟨(R u79 Z327 79),(R (R Z4792 u78 78) u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u65 Z1694 65),(R (R Z5561 u45 45) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2738 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3725⟩,⟨⟨(R u1 Z814 1),Z5194,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,(R Z5778 u106 106),Z1959,Z1959⟩,⟨(R Z2906 u128 128),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4001 u78 78)⟩,⟨⟨(R u86 Z1119 86),(R Z5325 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2162 u46 46),Z6170,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3052,(R (R Z7783 u46 46) u95 95),Z3052,Z3052⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4629 u45 45) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1404,(R Z5480 u91 91),Z1404,Z1404⟩,⟨Z2623,(R Z6956 u47 47),Z2623,Z2623⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R Z4823 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1787,Z5586,Z1787,Z1787⟩,⟨(R u53 Z2755 53),Z7238,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩,⟨⟨Z938,(R (R Z5227 u45 45) u109 109),Z938,Z938⟩,⟨(R Z1998 u47 47),Z5809,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2932 121),(R (R Z7627 u46 46) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4196 u91 91)⟩,⟨⟨Z1162,Z5371,Z1162,Z1162⟩,⟨Z2235,(R (R Z6492 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4670 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1496 u95 95),(R Z5502 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2670,(R Z6998 u47 47),Z2670,Z2670⟩,Z3583⟩,⟨⟨(R Z514 u15 15),(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u4 Z1825 4),(R (R (R Z5709 u45 45) u106 106) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3840⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5269 u45 45) u106 106) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R (R Z5829 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R (R Z7682 u46 46) u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4244⟩,⟨⟨(R u96 (R u86 Z1219 86) 96),Z5389,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2264,(R (R Z6670 u64 64) u128 128),Z2264,Z2264⟩,Z3209,Z4414⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4716,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1539 96),(R Z5542 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2710,(R (R Z7067 u64 64) u128 128),Z2710,Z2710⟩,Z3647⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4884 u78 78) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1862 68),Z5744,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2845 117),Z7495,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3878⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5292 u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R Z2081 u72 72) u112 112),Z5859,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u57 Z3000 57),(R (R Z7737 u46 46) u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4284 u45 45) u109 109)⟩,⟨⟨Z1299,Z5413,Z1299,Z1299⟩,⟨(R u79 Z2446 79),(R Z6775 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3341,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4584 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1347,(R (R Z5464 u91 91) u106 106),Z1347,Z1347⟩,⟨Z2583,(R (R Z6883 u64 64) u128 128),Z2583,Z2583⟩,Z3424⟩,⟨⟨(R u4 Z341 4),(R (R Z4799 u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1729,(R (R Z5565 u45 45) u109 109),Z1729,Z1729⟩,⟨(R u117 Z2742 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩,⟨⟨(R u65 Z849 65),Z5204,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,(R Z5788 u106 106),Z1965,Z1965⟩,⟨(R Z2910 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R (R Z4021 u78 78) u112 112)⟩,⟨⟨(R u86 Z1125 86),(R (R Z5332 u45 45) u109 109),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨(R Z3075 u64 64),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4636 u45 45) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1420 u32 32),(R (R (R Z5484 u45 45) u91 91) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2645,(R Z6967 u46 46),Z2645,Z2645⟩,Z3545⟩,⟨⟨Z436,(R (R Z4842 u78 78) u112 112),Z436,Z436⟩,⟨Z1799,(R Z5667 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2761 53),(R Z7253 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3799⟩,⟨⟨(R Z964 u91 91),Z5233,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2009,Z5816,Z2009,Z2009⟩,⟨(R u121 Z2936 121),(R Z7639 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4210⟩,⟨⟨(R Z1179 u95 95),(R (R Z5375 u106 106) u112 112),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2239,Z6549,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7842 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4682,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1500,(R Z5507 u91 91),Z1500,Z1500⟩,⟨Z2689,(R Z7007 u95 95),Z2689,Z2689⟩,Z3591⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4867 u78 78) u106 106),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z5717 u45 45) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),(R Z7349 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3859⟩,⟨⟨(R u68 Z999 68),(R Z5274 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2039,(R (R Z5833 u45 45) u109 109),Z2039,Z2039⟩,⟨(R u57 Z2952 57),(R Z7688 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4252⟩,⟨⟨Z1235,(R (R Z5393 u45 45) u109 109),Z1235,Z1235⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6685 u64 64) u128 128),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R (R Z3235 u47 47) u64 64),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4726,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1568,(R Z5546 u106 106),Z1568,Z1568⟩,⟨Z2716,Z7093,Z2716,Z2716⟩,Z3691⟩,⟨⟨Z669,(R Z4890 u78 78),Z669,Z669⟩,⟨(R u53 Z1874 53),(R (R (R Z5753 u45 45) u106 106) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2857,Z7516,Z2857,Z2857⟩,Z3882⟩,⟨⟨(R u117 Z1062 117),Z5302,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2105 u45 45),Z5867,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u57 Z3010 57),(R Z7756 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4290⟩,⟨⟨Z1310,(R Z5420 u91 91),Z1310,Z1310⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6826 u47 47),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3355,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4596 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,(R (R Z5469 u91 91) u106 106),Z1358,Z1358⟩,⟨Z2602,(R (R Z6900 u64 64) u128 128),Z2602,Z2602⟩,Z3430⟩,⟨⟨Z387,(R (R Z4809 u78 78) u91 91),Z387,Z387⟩,⟨Z1750,(R Z5571 u112 112),Z1750,Z1750⟩,⟨(R u117 Z2747 117),(R (R Z7167 u46 46) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩,⟨⟨(R Z887 u22 22),(R (R Z5212 u91 91) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1971,(R (R Z5792 u45 45) u109 109),Z1971,Z1971⟩,⟨(R u57 Z2918 57),(R Z7588 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4032 u78 78)⟩,⟨⟨Z1129,Z5339,Z1129,Z1129⟩,⟨Z2219,Z6377,Z2219,Z2219⟩,⟨Z3094,(R (R Z7812 u46 46) u47 47),Z3094,Z3094⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4644 u45 45) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1444 u76 76) u91 91),(R (R Z5488 u91 91) u112 112),(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨Z2659,(R Z6978 u46 46),Z2659,Z2659⟩,Z3563⟩,⟨⟨Z461,(R (R (R Z4851 u45 45) u78 78) u109 109),Z461,Z461⟩,⟨Z1808,(R (R Z5685 u45 45) u109 109),Z1808,Z1808⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7275 u47 47),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3826⟩,⟨⟨(R Z969 u91 91),(R (R Z5250 u45 45) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2013,(R (R (R Z5820 u45 45) u109 109) u112 112),Z2013,Z2013⟩,⟨(R u121 Z2940 121),(R Z7649 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4222 u45 45) u109 109)⟩,⟨⟨Z1189,(R Z5381 u106 106),Z1189,Z1189⟩,⟨Z2243,(R (R Z6567 u64 64) u128 128),Z2243,Z2243⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7849 u46 46) u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4691,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1519,(R Z5525 u112 112),Z1519,Z1519⟩,⟨Z2694,(R (R Z7021 u64 64) u128 128),Z2694,Z2694⟩,Z3613⟩,⟨⟨(R u4 Z560 4),(R Z4873 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1838 4),Z5722,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),(R (R Z7366 u46 46) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3864⟩,⟨⟨(R u68 Z1008 68),Z5281,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2052,(R (R Z5837 u45 45) u109 109),Z2052,Z2052⟩,⟨(R u57 Z2956 57),(R Z7699 u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4258⟩,⟨⟨(R u57 Z1250 57),(R Z5397 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R (R Z3260 u95 95) u128 128),Z4498⟩⟩,⟨⟨⟨Z225,(R (R (R Z4776 u45 45) u78 78) u109 109),Z225,Z225⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5550 u106 106),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u53 Z2722 53),(R Z7115 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3708⟩,⟨⟨(R u80 (R u79 Z736 79) 80),(R Z4895 u78 78),(R u80 (R u79 Z736 79) 80),(R u80 (R u79 Z736 79) 80)⟩,⟨(R u117 Z1909 117),(R (R (R Z5763 u45 45) u106 106) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2880 u64 64),(R (R Z7530 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3886⟩,⟨⟨(R u86 Z1103 86),Z5309,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2140,(R Z6016 u46 46),Z2140,Z2140⟩,⟨(R u57 Z3014 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4302⟩,⟨⟨Z1316,(R Z5425 u91 91),Z1316,Z1316⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6844 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382,(R Z4555 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4612,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1367,(R Z5476 u91 91),Z1367,Z1367⟩,⟨Z2609,(R Z6928 u46 46),Z2609,Z2609⟩,Z3491⟩,⟨⟨(R u1 Z405 1),(R Z4815 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1763 u106 106),Z5579,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2751 117),Z7217,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩,⟨⟨(R u86 Z908 86),(R Z5220 u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1975,(R Z5797 u112 112),Z1975,Z1975⟩,⟨(R u57 Z2927 57),(R (R Z7601 u46 46) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4046 u78 78)⟩,⟨⟨Z1143,(R Z5363 u106 106),Z1143,Z1143⟩,⟨Z2224,(R (R Z6448 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z3101 u128 128),(R Z7820 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4652 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1469,(R (R Z5493 u91 91) u112 112),Z1469,Z1469⟩,⟨Z2665,(R Z6989 u47 47),Z2665,Z2665⟩,Z3575⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z4855 u78 78),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1816,Z5697,Z1816,Z1816⟩,⟨(R u117 Z2787 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩,⟨⟨(R u4 Z978 4),(R Z5261 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2026,(R (R Z5825 u45 45) u109 109),Z2026,Z2026⟩,⟨(R u121 Z2944 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4234⟩,⟨⟨(R (R Z1208 u22 22) u32 32),Z5385,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2254,(R (R Z6626 u64 64) u128 128),Z2254,Z2254⟩,Z3201,Z4405⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4702,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1531 86),(R Z5535 u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2703,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2703,Z2703⟩,Z3639⟩,⟨⟨Z607,(R (R (R Z4879 u45 45) u78 78) u109 109),Z607,Z607⟩,⟨(R u68 Z1854 68),(R (R Z5727 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2835 117),(R (R Z7392 u46 46) u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3874⟩,⟨⟨(R u68 Z1015 68),(R (R Z5288 u45 45) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2068,(R Z5849 u112 112),Z2068,Z2068⟩,⟨(R u121 Z2977 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4276 u106 106)⟩,⟨⟨(R u121 Z1280 121),Z5404,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6728 u47 47),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3319,(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R Z4783 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u1 Z1663 1),Z5556,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R Z7125 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3716⟩,⟨⟨(R u79 Z746 79),(R Z4900 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1946 u46 46),(R (R (R Z5767 u45 45) u106 106) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2885 u64 64),(R Z7553 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z3985 u78 78)⟩,⟨⟨(R u86 Z1113 86),(R Z5316 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2157 u46 46),(R (R Z6100 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3028 121),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z4310⟩,⟨⟨Z1329,(R Z5430 u91 91),Z1329,Z1329⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3388,(R Z4568 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4578 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1339,(R (R Z5457 u91 91) u112 112),Z1339,Z1339⟩,⟨Z2576,(R Z6879 u46 46),Z2576,Z2576⟩,Z3417⟩,⟨⟨(R Z330 u72 72),(R Z4795 u78 78),(R Z330 u72 72),(R Z330 u72 72)⟩,⟨(R u65 Z1698 65),(R (R Z5562 u45 45) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2739 117),(R Z7137 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3726⟩,⟨⟨(R u65 Z840 65),(R Z5198 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,(R Z5781 u106 106),Z1961,Z1961⟩,⟨(R Z2907 u128 128),(R (R Z7566 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4008 u78 78)⟩,⟨⟨(R u86 Z1122 86),(R Z5326 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,(R Z6220 u46 46),Z2189,Z2189⟩,⟨Z3072,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3072,Z3072⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4630 u45 45) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1415 u32 32),(R (R (R (R Z5481 u45 45) u91 91) u109 109) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2634,Z6957,Z2634,Z2634⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R Z4824 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1788,Z5654,Z1788,Z1788⟩,⟨(R u53 Z2756 53),Z7242,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩,⟨⟨Z940,(R Z5228 u112 112),Z940,Z940⟩,⟨Z2004,Z5813,Z2004,Z2004⟩,⟨(R u121 Z2933 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4198⟩,⟨⟨(R Z1176 u95 95),Z5372,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2236,(R Z6520 u46 46),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7834 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4373⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4672 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1497 u95 95),(R Z5504 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2671,Z6999,Z2671,Z2671⟩,Z3585⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4861 u78 78) u106 106) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1827 4),(R (R Z5710 u106 106) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z7339 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3841⟩,⟨⟨(R u4 Z987 4),(R Z5271 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2032,(R (R Z5830 u45 45) u109 109),Z2032,Z2032⟩,⟨(R u57 Z2949 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4246⟩,⟨⟨(R u86 Z1221 86),(R (R (R Z5390 u45 45) u109 109) u112 112),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2266,(R Z6673 u46 46),Z2266,Z2266⟩,(R (R Z3232 u47 47) u64 64),Z4416⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4718,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R (R Z5543 u45 45) u106 106) u109 109),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2713,Z7087,Z2713,Z2713⟩,Z3651⟩,⟨⟨Z657,(R (R Z4885 u78 78) u112 112),Z657,Z657⟩,⟨(R u68 Z1863 68),Z5745,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2846 117),(R Z7508 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3879⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5293 u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5861,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u57 Z3001 57),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4285 u112 112)⟩,⟨⟨Z1300,Z5414,Z1300,Z1300⟩,⟨(R u79 Z2447 79),(R Z6802 u46 46),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3351,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4586 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1349,(R (R (R (R Z5465 u45 45) u91 91) u106 106) u109 109),Z1349,Z1349⟩,⟨Z2584,(R Z6897 u46 46),Z2584,Z2584⟩,Z3425⟩,⟨⟨(R u4 Z346 4),(R (R Z4802 u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1734,(R Z5566 u112 112),Z1734,Z1734⟩,⟨(R u117 Z2743 117),(R Z7159 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3759⟩,⟨⟨(R u65 Z851 65),Z5206,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R (R (R Z5789 u45 45) u109 109) u112 112),Z1966,Z1966⟩,⟨(R Z2911 u128 128),Z7578,(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4025 u78 78)⟩,⟨⟨(R u86 Z1126 86),(R Z5333 u112 112),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2210 u47 47),Z6274,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3076,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3076,Z3076⟩,(R (R (R Z4338 u45 45) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4638 u45 45) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z5485 u45 45) u91 91) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2646,(R Z6968 u47 47),Z2646,Z2646⟩,Z3547⟩,⟨⟨Z440,(R Z4845 u78 78),Z440,Z440⟩,⟨Z1802,(R Z5670 u106 106),Z1802,Z1802⟩,⟨(R u117 Z2780 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3801⟩,⟨⟨Z966,Z5234,Z966,Z966⟩,⟨Z2010,(R (R (R Z5817 u45 45) u109 109) u112 112),Z2010,Z2010⟩,⟨(R u121 Z2937 121),(R Z7640 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4214 u106 106)⟩,⟨⟨(R Z1180 u95 95),(R Z5378 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2240,(R Z6556 u46 46),Z2240,Z2240⟩,⟨Z3158,(R (R Z7843 u46 46) u47 47),Z3158,Z3158⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4685,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1506,(R Z5508 u91 91),Z1506,Z1506⟩,⟨Z2691,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2691,Z2691⟩,Z3593⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1834 4),Z5719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3860⟩,⟨⟨(R u68 Z1002 68),(R Z5275 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2044,(R (R Z5834 u45 45) u109 109),Z2044,Z2044⟩,⟨(R u57 Z2953 57),Z7691,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4253 u91 91)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5394 u45 45) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6686 u64 64) u128 128),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R Z3237 u47 47),(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4730,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1571,(R Z5547 u106 106),Z1571,Z1571⟩,⟨Z2717,(R (R Z7094 u64 64) u128 128),Z2717,Z2717⟩,Z3696⟩,⟨⟨(R u80 (R u79 Z732 79) 80),(R Z4891 u78 78),(R u80 (R u79 Z732 79) 80),(R u80 (R u79 Z732 79) 80)⟩,⟨(R u117 Z1900 117),(R Z5760 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2859,(R Z7518 u46 46),Z2859,Z2859⟩,Z3883⟩,⟨⟨(R u117 Z1064 117),Z5303,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4291⟩,⟨⟨Z1311,(R (R Z5421 u91 91) u106 106),Z1311,Z1311⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R Z6828 u64 64) u128 128),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3357,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4599,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1363,(R (R Z5472 u91 91) u106 106),Z1363,Z1363⟩,⟨Z2606,Z6904,Z2606,Z2606⟩,Z3441⟩,⟨⟨(R u1 Z389 1),(R (R Z4810 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u106 106),Z5574,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2748 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩,⟨⟨(R u86 Z895 86),(R (R Z5215 u91 91) u112 112),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1972,(R (R Z5793 u45 45) u109 109),Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4034 u78 78)⟩,⟨⟨Z1134,(R Z5353 u106 106),Z1134,Z1134⟩,⟨Z2220,Z6379,Z2220,Z2220⟩,⟨Z3098,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3098,Z3098⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4646 u45 45) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1447,(R (R Z5489 u91 91) u112 112),Z1447,Z1447⟩,⟨Z2660,(R Z6979 u47 47),Z2660,Z2660⟩,Z3564⟩,⟨⟨Z462,(R (R Z4852 u78 78) u112 112),Z462,Z462⟩,⟨Z1813,(R (R Z5686 u45 45) u109 109),Z1813,Z1813⟩,⟨(R u117 Z2784 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3827⟩,⟨⟨Z970,(R Z5251 u112 112),Z970,Z970⟩,⟨Z2014,(R (R (R Z5821 u45 45) u109 109) u112 112),Z2014,Z2014⟩,⟨(R u121 Z2941 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4224 u45 45) u109 109)⟩,⟨⟨Z1192,(R (R Z5382 u45 45) u109 109),Z1192,Z1192⟩,⟨Z2245,(R (R Z6568 u64 64) u128 128),Z2245,Z2245⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,Z4397⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4692,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1527 96),(R Z5532 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2697,(R Z7028 u47 47),Z2697,Z2697⟩,Z3620⟩,⟨⟨(R u4 Z561 4),(R Z4875 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1848 68),Z5724,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3866⟩,⟨⟨(R u68 Z1010 68),Z5282,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2053,(R Z5839 u112 112),Z2053,Z2053⟩,⟨(R u121 Z2973 121),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4265⟩,⟨⟨(R u121 Z1268 121),(R Z5399 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R (R Z2395 u106 106) u109 109) u112 112)⟩,(R (R Z3261 u95 95) u128 128),Z4505⟩⟩,⟨⟨⟨Z250,(R (R Z4777 u78 78) u112 112),Z250,Z250⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z5551 u45 45) u109 109),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u53 Z2724 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3710⟩,⟨⟨(R u80 (R u79 Z738 79) 80),(R Z4897 u78 78),(R u80 (R u79 Z738 79) 80),(R u80 (R u79 Z738 79) 80)⟩,⟨(R u117 Z1913 117),(R (R (R Z5764 u45 45) u106 106) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2881 u64 64),(R Z7533 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3895 u78 78)⟩,⟨⟨(R u86 Z1105 86),Z5310,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2145,(R Z6018 u47 47),Z2145,Z2145⟩,⟨(R u57 Z3015 57),(R Z7764 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4303⟩,⟨⟨Z1317,(R Z5427 u91 91),Z1317,Z1317⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3384,(R (R Z4563 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1394,(R Z5477 u91 91),Z1394,Z1394⟩,⟨Z2610,(R Z6929 u47 47),Z2610,Z2610⟩,Z3495⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1764 u106 106),Z5582,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2752 117),Z7221,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩,⟨⟨Z914,(R Z5221 u91 91),Z914,Z914⟩,⟨Z1976,(R Z5798 u112 112),Z1976,Z1976⟩,⟨(R u57 Z2929 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4048 u78 78)⟩,⟨⟨Z1146,(R (R Z5365 u45 45) u109 109),Z1146,Z1146⟩,⟨Z2230,(R Z6478 u46 46),Z2230,Z2230⟩,⟨(R Z3103 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4656 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1472,(R Z5498 u91 91),Z1472,Z1472⟩,⟨Z2666,Z6990,Z2666,Z2666⟩,Z3577⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4856 u78 78),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3833⟩,⟨⟨(R u4 Z980 4),Z5265,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2027,(R (R Z5826 u45 45) u109 109),Z2027,Z2027⟩,⟨(R u121 Z2945 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4236⟩,⟨⟨(R u96 (R u86 Z1210 86) 96),Z5386,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2256,Z6646,Z2256,Z2256⟩,(R Z3206 u128 128),Z4406⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4704,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1533,Z5539,Z1533,Z1533⟩,⟨Z2706,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2706,Z2706⟩,Z3641⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4880 u45 45) u78 78) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u68 Z1857 68),(R (R Z5728 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2836 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3875⟩,⟨⟨(R u68 Z1016 68),(R (R Z5289 u45 45) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2078 u72 72) u112 112),(R Z5851 u112 112),(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,⟨(R u121 Z2979 121),(R (R Z7727 u46 46) u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4278⟩,⟨⟨(R Z1282 u91 91),Z5407,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R Z6730 u64 64) u128 128),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3323,Z4520⟩⟩,⟨⟨⟨(R Z303 u15 15),(R (R Z4784 u78 78) u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u1 Z1668 1),Z5557,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2732 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3718⟩,⟨⟨(R u79 Z749 79),(R Z4901 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1949 u46 46),(R (R Z5770 u106 106) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2895,(R (R Z7560 u64 64) u128 128),Z2895,Z2895⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨(R u86 Z1114 86),(R (R (R Z5319 u45 45) u91 91) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2158 u46 46),(R Z6153 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3036 121),(R (R Z7768 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4311⟩,⟨⟨Z1335,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1335,Z1335⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6865 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3390,(R Z4570 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21689 ok21689)
