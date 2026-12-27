import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 990896381692985366) (lf 90117)) (node (lf 99517413531813) (lf 17046683655) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 13691027532) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143297191) (lf 1022431476434206768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646745) (lf 3227975) (lf 7969840204539308245024) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 11677319198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 963882477154910284) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 6125012663782550487052) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3424627) (lf 7674692312553558081592) (lf 11879587985)) (node (lf 132503030849705) (lf 11543511084) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192781) (lf 1144050653250650212) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 6936669404126758780942) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 927837189810274350) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974287270038) (lf 117659824472116) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103972048137830297584074776) (lf 1022420479572934678) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712016089) (lf 7969714097152671875092) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1204359) (lf 3408159) (lf 6789140494130157486106) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1117005966212005966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042021443) (lf 819284) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454227497) (lf 972880880249536572) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 8560262115688654241824) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 14630469662) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504331) (lf 963883576666538062) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 8560009903114404757516) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7969930291925018607676) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 9372062976718496792620) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360086160) (lf 1022431474018287628) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121131109) (lf 7305649321597894688782) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093911053) (lf 1116991672560844852) (lf 4093911053) (lf 4093911053)) (node (lf 136901614280857) (lf 1144013269855010868) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853203) (lf 1022424877887946778) (lf 14832853203) (lf 14832853203)) (node (lf 1711436586065756220) (lf 7969822183543728963604) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1220741) (lf 3457325) (lf 990896381961420826) (lf 1220741)) (node (lf 11879653541) (lf 117656670470230) (lf 11879653541) (lf 11879653541)) (node (lf 113812943986883) (lf 131956025983066) (lf 113812943986883) (lf 113812943986883)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421))) (node (node (lf 43432789811215) (lf 3490139) (lf 990895283120865316) (lf 43432789811215)) (node (lf 91277957943849737030778894) (lf 117653516222494) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 1135026961187029076) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 990896381021896716) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044749778950) (lf 245767) (lf 8560262136579375169606) (lf 10256777031044749778950)) (node (lf 103916265447603) (lf 139649654702126) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486623764) (lf 1022420479036063758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 7969849201842958352398) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551681742394114621454) (lf 13825064967) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 105015911276699) (lf 12482936890) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114554575) (lf 1022431475360464928) (lf 17114554575) (lf 17114554575)) (node (lf 2089207) (lf 8560262109091584475156) (lf 2089207) (lf 2089207)))) (node (node (node (lf 335897) (lf 3359035) (lf 7674593220167616217120) (lf 335897)) (node (lf 12550791339) (lf 138547525812320) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 136354877866086) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 5682263784414951669772) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 3457383) (lf 990893084902883376) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 138546787418142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448523) (lf 8855473100950141190230) (lf 14027448523) (lf 14027448523)) (node (lf 132506789224625) (lf 990873291411587086) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893333) (lf 11543085063) (lf 10268893333) (lf 10268893333)) (node (lf 12819308723) (lf 8855401021365870575662) (lf 12819308723) (lf 12819308723)) (node (lf 14430134471) (lf 1022418280415428628) (lf 14430134471) (lf 14430134471)) (node (lf 66527500640313) (lf 6789095454835348815892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805772432) (lf 15435874309) (lf 10805772432) (lf 10805772432)) (node (lf 68723570810925) (lf 1116994970223018042) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859747) (lf 1044959919126413348) (lf 1859747) (lf 1859747)) (node (lf 3195139) (lf 7010483406417541988374) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 1044956069896192022) (lf 155659)) (node (lf 810742502000967812) (lf 963882479503720524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551866543) (lf 139651667968076) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 1044959919931719728) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3375437) (lf 7969849211738563002400) (lf 1006739467)) (node (lf 103915460059301) (lf 837768490630152222) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107537483) (lf 9371909871923351961676) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 7674539165976971395084) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3408249) (lf 7674701319752812838968) (lf 1204243)) (node (lf 797232803100295312) (lf 138550008840236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901283135817486237712) (lf 1022399588180606988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 7969687072256372719630) (lf 2023651) (lf 2023651))) (node (node (lf 119859250946194) (lf 1080959575597105159) (lf 119859250946194) (lf 119859250946194)) (node (lf 1515577) (lf 126455917625396) (lf 1515577) (lf 1515577)) (node (lf 136354006221000) (lf 1022435872735952918) (lf 136354006221000) (lf 136354006221000)) (node (lf 9187586568371679461560) (lf 6789140490831622602772) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335435) (lf 3195173) (lf 990883187821690906) (lf 1335435)) (node (lf 3825541159) (lf 117653516222471) (lf 3825541159) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 16912449620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 1044959920737026108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167751181) (lf 3359063) (lf 6789194542823244169252) (lf 5167751181)) (node (lf 8707709976289488486540) (lf 16107044894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1117005965339426894) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 7674584201973245181964) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704687637) (lf 3408255) (lf 990906279982137406) (lf 5704687637)) (node (lf 1466515) (lf 8855274920576303972398) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 1044959917515800588) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 7674593210272011567118) (lf 8389566517) (lf 8389566517))) (node (node (lf 1279055281669750796) (lf 12483338298) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 34638576115755) (lf 98962758172724) (lf 34638576115755) (lf 34638576115755)) (node (lf 14698569931) (lf 124809334964250) (lf 14698569931) (lf 14698569931)) (node (lf 16980549821) (lf 7674692292762348781588) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 188423) (lf 3211569) (lf 990906277566218266) (lf 188423)) (node (lf 15637815465) (lf 119855693725786) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 819296) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 1022435876628267088) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3408225) (lf 6789194543922755797030) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 126450682986526) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 126450683117652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 990906276626694156) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 9060384798) (lf 1044956074325377112) (lf 963853893275631750)) (node (lf 103916265447573) (lf 918829988206706734) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 936826794463068174) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7969930266636251168782) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846489) (lf 14362386518) (lf 2214846489) (lf 2214846489)) (node (lf 9224227824150620029082) (lf 12483067962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17047437526) (lf 1044959918857977888) (lf 17047437526) (lf 17047437526)) (node (lf 2089151) (lf 6493947550754970746902) (lf 2089151) (lf 2089151)))) (node (node (node (lf 1187975) (lf 3506491) (lf 6936768493214165762080) (lf 1187975)) (node (lf 6862972516324592599178) (lf 126452897726564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 138554572243056) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 6493920523659648335884) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 3309929) (lf 7305757426680649449520) (lf 3288473613)) (node (lf 62125695688749) (lf 783720899873718316) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730831) (lf 119853479100506) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 6124994650483552600078) (lf 958563) (lf 958563))) (node (node (lf 10805780629) (lf 94563637493767) (lf 10805780629) (lf 10805780629)) (node (lf 12819308695) (lf 1080959575597514798) (lf 12819308695) (lf 12819308695)) (node (lf 16577650839) (lf 936830092997951508) (lf 16577650839) (lf 16577650839)) (node (lf 113643491687329514818043960) (lf 7674539170375017906196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 981886979791339578) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280612) (lf 1022424878693253158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 990879889018322966) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 6936696432321592819738) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 13825245262) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 936849884207251512) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403029131) (lf 3359055) (lf 7969876233336327274528) (lf 10403029131)) (node (lf 97318390243469) (lf 12482723870) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 1080976068271964236) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 6125039685380314759180) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 3506553) (lf 7231979464182001549372) (lf 10403094675)) (node (lf 1080961229026295952) (lf 94564443127852) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 1022408384273760268) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056403) (lf 6789122473134578204686) (lf 2056403) (lf 2056403))) (node (node (lf 2214813717) (lf 12080021511) (lf 2214813717) (lf 2214813717)) (node (lf 1405189058262794264) (lf 139650057355316) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117012018962432152) (lf 1022405086678351898) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007675) (lf 7969732111551181389844) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3326245) (lf 6936804518712649908250) (lf 1597603)) (node (lf 7046766629) (lf 9060483156) (lf 7046766629) (lf 7046766629)) (node (lf 109964384813188) (lf 126458199326806) (lf 109964384813188) (lf 109964384813188)) (node (lf 136905372803273) (lf 1022435875420307518) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 3178841) (lf 6936804524210208047140) (lf 112711552835723)) (node (lf 26941189349415) (lf 927853678659469342) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124496039062568972) (lf 981902372551442516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194319) (lf 990888684440387596) (lf 16175194319) (lf 16175194319))) (node (node (lf 83572884127876) (lf 3539327) (lf 8560181070686570725444) (lf 83572884127876)) (node (lf 31339638579237) (lf 117659421818926) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 1022401787338113038) (lf 14430134467) (lf 14430134467)) (node (lf 16980582645) (lf 990888684574605326) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121435) (lf 102263507550266) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178115550791936065562) (lf 1144013269855109172) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103053766861) (lf 1022408385615937568) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104664395965) (lf 990896381558767636) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1237127) (lf 3375413) (lf 6125057710773940551712) (lf 1237127)) (node (lf 3154485291) (lf 1117012563281772634) (lf 3154485291) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 16912449632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 124809335472216) (lf 811083) (lf 811083))) (node (node (lf 113811198697611) (lf 3514795) (lf 8560118003799113007142) (lf 113811198697611)) (node (lf 131403519221903) (lf 1117010363385823262) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1117019159478976596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 5534689832924518449166) (lf 16175194289) (lf 16175194289))) (node (node (lf 3825410071) (lf 131950455947294) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 8855364992568851546158) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384979) (lf 138003474399246) (lf 14564384979) (lf 14564384979)) (node (lf 17114783959) (lf 5682272796012252938260) (lf 17114783959) (lf 17114783959))) (node (node (lf 53328528793617) (lf 786437) (lf 53328528793617) (lf 53328528793617)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 193520556769360) (lf 1022420480512458788) (lf 193520556769360) (lf 193520556769360)) (node (lf 17114800369) (lf 7305604289999667413014) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1187973) (lf 3547567) (lf 8560081971703559094304) (lf 1187973)) (node (lf 33538393350181) (lf 1080990363466727526) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 139654889193596) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 7231790286609372577804) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 3285391) (lf 8560136023695180660784) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 9371756731943835041836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13893165199) (lf 126450683117664) (lf 13893165199) (lf 13893165199)) (node (lf 974931) (lf 7010438366023221690382) (lf 974931) (lf 974931))) (node (node (lf 14563942553) (lf 1035922481221517356) (lf 14563942553) (lf 14563942553)) (node (lf 16577405079) (lf 102266661453876) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882133) (lf 1044959918052671508) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 6051252713483388846100) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8338730055520019054755) (lf 16643981317) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916332548268) (lf 1080966172667281466) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731273252903) (lf 1022435873809694758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227913) (lf 7010555464011580047382) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 7674566195271317061658) (lf 1204357)) (node (lf 11745419427) (lf 113258623959118) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 139651802185806) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1044959920468590648) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3244369) (lf 7969930276531855818784) (lf 11476787339)) (node (lf 130304007577741) (lf 13690830878) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 963883575726997582) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 7010483400919983849484) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 3391869) (lf 8560145037491505184828) (lf 12013723795)) (node (lf 3959840803) (lf 1035922479141093420) (lf 3959840803) (lf 3959840803)) (node (lf 1080978823360118984) (lf 1130506869958737932) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1728691) (lf 7674566188674247294990) (lf 1728691) (lf 1728691))) (node (node (lf 4093861909) (lf 98964972798004) (lf 4093861909) (lf 4093861909)) (node (lf 16711622837) (lf 963869282075836468) (lf 16711622837) (lf 16711622837)) (node (lf 1558312547387064346) (lf 1022413882771505178) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056379) (lf 6936768486617095995412) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3260711) (lf 7969840201240773361690) (lf 172037)) (node (lf 11342766245) (lf 126450682986503) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 139652339056726) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110232232) (lf 1022435875822960708) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 918828891447050372) (lf 3359067) (lf 8560118002699601379364) (lf 918828891447050372)) (node (lf 34637904994319) (lf 113255335444510) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 1080981565829988436) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 98965106622494) (lf 8560262135479863541828) (lf 1237015)) (node (lf 33538661720085) (lf 126455514972206) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 1022407284896333838) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 7010609502809062080526) (lf 2023543) (lf 2023543))) (node (node (lf 17044242358287) (lf 1116994971095728186) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559963) (lf 9150666023434607001652) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553297944780) (lf 1130506871300915232) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529086) (lf 8560172037099036901396) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139269) (lf 3227961) (lf 7674584212968361459744) (lf 139269)) (node (lf 11611234467) (lf 126452897726560) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 16643981412) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 5903597691702104670220) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 3457381) (lf 990906278371524646) (lf 927837190414786694)) (node (lf 105015105872015) (lf 6711672862) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551622) (lf 1035945568885309526) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177905) (lf 6936642382528994508814) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972893717) (lf 139647037456414) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 95663954755630) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384919) (lf 1022405086275698708) (lf 14564384919) (lf 14564384919)) (node (lf 2023639) (lf 990874391325884436) (lf 2023639) (lf 2023639))) (node (node (lf 10805772432) (lf 819205) (lf 10805772432) (lf 10805772432)) (node (lf 4094124077) (lf 8855364999165921312826) (lf 4094124077) (lf 4094124077)) (node (lf 827491) (lf 1022431475628900388) (lf 827491) (lf 827491)) (node (lf 17047716088) (lf 6125039690877872898070) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 1253521) (lf 3293509) (lf 990893083829141536) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 1144046255808168048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 112156629172300) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 8559955859918876213260) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 3457393) (lf 990906279042613296) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 113261241024556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412365) (lf 1117019159478976608) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 5903651735997144842254) (lf 679987) (lf 679987))) (node (node (lf 3959676955) (lf 1144008872278605868) (lf 3959676955) (lf 3959676955)) (node (lf 16577454247) (lf 9371783757939645825076) (lf 16577454247) (lf 16577454247)) (node (lf 66526963769417) (lf 1130491477466808342) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114361) (lf 6936696429023057936404) (lf 16712114361) (lf 16712114361))) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150149804) (lf 13690896460) (lf 138551150149804) (lf 138551150149804)) (node (lf 131407277777063) (lf 1022420481317765168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 7010609507207108591638) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 990900779739562006) (lf 155653)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216607263) (lf 131955086458956) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266394310) (lf 1022435874480783408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 3260743) (lf 990895282852429856) (lf 1646761)) (node (lf 97318390292645) (lf 95663149137950) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 8486466156383682871372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693613) (lf 6493947545257412608012) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3506547) (lf 7969840217733447778360) (lf 14027071633)) (node (lf 132503030849681) (lf 11543543852) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750395921) (lf 9298276032309361573990) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007251) (lf 7010456380421731205134) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868939) (lf 95666572099630) (lf 120409073868939) (lf 120409073868939)) (node (lf 1107986675349635222) (lf 119858847760436) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103972048137830297449857048) (lf 1022424877619511318) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712016057) (lf 990879888884105236) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1335431) (lf 3490079) (lf 7969732114849716273178) (lf 1335431)) (node (lf 1384489) (lf 1135020364855738446) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 15435874388) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 1022435875286089788) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3424597) (lf 1044956070567280672) (lf 1155085)) (node (lf 6936768500368374268044) (lf 786462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8043708269824413548682) (lf 8486466157483194499150) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 6493992581253686394892) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 3539325) (lf 990906279847919676) (lf 1220629)) (node (lf 12148170899) (lf 98967723868206) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823225868432) (lf 1022435872064864268) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131093) (lf 6789149494732342476814) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093812749) (lf 1135006071070359604) (lf 4093812749) (lf 4093812749)) (node (lf 1116994424494424216) (lf 963869283015376948) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832853195) (lf 1022425977399590938) (lf 14832853195) (lf 14832853195)) (node (lf 1711436586065690684) (lf 990893083023835156) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1351813) (lf 3522861) (lf 990899680496353306) (lf 1351813)) (node (lf 12416524453) (lf 1035945570965700694) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497987) (lf 136354072559706) (lf 118210990497987) (lf 118210990497987)) (node (lf 893027) (lf 124809335324742) (lf 893027) (lf 893027))) (node (node (lf 43433863553039) (lf 3539291) (lf 8560136017098110894116) (lf 43433863553039)) (node (lf 97318524510375) (lf 119852807913502) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 6711672916) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 7969876222341210996748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 1105950) (lf 990910679236673616) (lf 10268893331)) (node (lf 101716973740197) (lf 7600977388355065577518) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 1022421578547707918) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 990896381156114446) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551816850933027127318) (lf 1089620) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 105015911211163) (lf 117660227125306) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114521807) (lf 1022435873407041568) (lf 17114521807) (lf 17114521807)) (node (lf 17114783935) (lf 1044956069761974292) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 598041) (lf 3391803) (lf 990883188224344096) (lf 598041)) (node (lf 11745452171) (lf 139646903238752) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 138553901154406) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 5903624713299868942348) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 3178857) (lf 8560118009296671146032) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 1117019159478976542) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300559) (lf 9150621006130030886998) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174948529) (lf 8559955861018387841038) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805780631) (lf 11543830572) (lf 10805780631) (lf 10805780631)) (node (lf 12416606375) (lf 9298122879135705120814) (lf 12416606375) (lf 12416606375)) (node (lf 14430134423) (lf 1022420479438716948) (lf 14430134423) (lf 14430134423)) (node (lf 13872496543863466164312) (lf 6936669407425293664276) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805772432) (lf 15436128358) (lf 10805772432) (lf 10805772432)) (node (lf 8389107765) (lf 1144016568389894202) (lf 8389107765) (lf 8389107765)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 7305631311597431685142) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 6125039693076896153626) (lf 286731)) (node (lf 810742502202318980) (lf 112159246516300) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17114325167) (lf 13825114190) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243941) (lf 1022420481854636088) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812045835) (lf 3440973) (lf 990896382364074016) (lf 1812045835)) (node (lf 95119232770189) (lf 12080021534) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 112156897706060) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 7969687071156861091852) (lf 16980517101) (lf 16980517101))) (node (node (lf 1543675923) (lf 3424633) (lf 8560145035292481929272) (lf 1543675923)) (node (lf 1080961229026328744) (lf 139649520484396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901350691461298454544) (lf 1022401787203895308) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 990876589946519566) (lf 2023635) (lf 2023635))) (node (node (lf 119859250946186) (lf 1116988374025961518) (lf 119859250946186) (lf 119859250946186)) (node (lf 1405154423310975000) (lf 131953475846196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311374549144) (lf 124809334931478) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 6936714443421567451156) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3227941) (lf 6936768489915630878746) (lf 1597579)) (node (lf 7046766631) (lf 6443139077) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 17046683732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 1022424880303865918) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 6936768495413189017636) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 16643981342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 9150621001731984375886) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 990882087370522636) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840614172431630340) (lf 3441023) (lf 990910678028714046) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 112161863598126) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1022398488803180558) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 990883187016384526) (lf 7852564565) (lf 7852564565))) (node (node (lf 1279055281669701644) (lf 12483354682) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 94905178124558541550665770) (lf 1035926877187604532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569883) (lf 138003474497562) (lf 14698569883) (lf 14698569883)) (node (lf 16980484317) (lf 7969840197942238478356) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 319495) (lf 3244337) (lf 990910675612794906) (lf 319495)) (node (lf 15637881001) (lf 119853479051271) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 15435874400) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 124809335406672) (lf 909411) (lf 909411))) (node (node (lf 81605370723237347941498886) (lf 3440993) (lf 6936768496512700645414) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 131948912214046) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 131948912345172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 990910674673270796) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 9060483102) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 8855355985369596788782) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 1022431474152505358) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 990906276760911886) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846481) (lf 14362001415) (lf 2214846481) (lf 2214846481)) (node (lf 9224227824150619963546) (lf 126456320278586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17047437518) (lf 1022408385884373028) (lf 17047437518) (lf 17047437518)) (node (lf 17114783935) (lf 6789095455934860443670) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1253511) (lf 3522875) (lf 7010555469509138186272) (lf 1253511)) (node (lf 1417261) (lf 136348368306276) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 139654083887216) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 6789068428839538032652) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 3342697) (lf 7674692308155511570480) (lf 5435957261)) (node (lf 62125695688745) (lf 98967589650476) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448463) (lf 1080983764853325914) (lf 14027448463) (lf 14027448463)) (node (lf 958547) (lf 6493929531958414721038) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 981879285692973100) (lf 12416393365) (lf 12416393365)) (node (lf 16577454265) (lf 1080959575597547566) (lf 16577454265) (lf 16577454265)) (node (lf 9076770979996205891734) (lf 1022431474555158548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130793) (lf 7969687075554907602964) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013838499) (lf 16107217008) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021045) (lf 981886980059775034) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598382910851810972958756) (lf 1022425978204897318) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 8560009908611962896406) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 7010483408616565243930) (lf 548899)) (node (lf 10847144904496058220550) (lf 113255335444487) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624713411) (lf 131955220676686) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1022431476971077688) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3408207) (lf 990899680899006496) (lf 11476770955)) (node (lf 130304007577765) (lf 102260219002910) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 1117004865827799116) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 6493974566855176880140) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013707411) (lf 3187075) (lf 7674701321951836094524) (lf 12013707411)) (node (lf 1080961228892078224) (lf 1116987273641623596) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 1022413881831981068) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056371) (lf 6936696425724523053070) (lf 2056371) (lf 2056371))) (node (node (lf 2214813709) (lf 927840488210939956) (lf 2214813709) (lf 2214813709)) (node (lf 11511308765289616048152) (lf 7600977391653600460852) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136354006106264) (lf 1130491477735243802) (lf 136354006106264) (lf 136354006106264)) (node (lf 2072827) (lf 990882087907393556) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 990893083426488346) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 8926298196) (lf 3825606697) (lf 3825606697)) (node (lf 112163408068740) (lf 131955757547606) (lf 112163408068740) (lf 112163408068740)) (node (lf 136905372803241) (lf 124809335259198) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552868493) (lf 3227993) (lf 7674674287159932289060) (lf 112711552868493)) (node (lf 26941189349391) (lf 963882476215304222) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531337228) (lf 117654187327572) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194287) (lf 6936804511016068513804) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 136348368306183) (lf 7969930296323065118788) (lf 810731505810817156)) (node (lf 33538930286629) (lf 119858445107246) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1130488178395004942) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 6936804512115580141582) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022421519) (lf 102263641866298) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124557991190806554) (lf 1116991671688265780) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832845004) (lf 1022413883174158368) (lf 14832845004) (lf 14832845004)) (node (lf 9335178535360133824700) (lf 7305793440084505690132) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1368199) (lf 3424565) (lf 6493992592248802672672) (lf 1368199)) (node (lf 3959791659) (lf 6711672839) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 17046683744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 138003475005528) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 3375461) (lf 7969840207837843128358) (lf 783705509597364358)) (node (lf 105015105904807) (lf 119853210615838) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898083468) (lf 1117024657037197396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 5682263785514463297550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893719) (lf 136348368306206) (lf 5972893719) (lf 5972893719)) (node (lf 134702322458773) (lf 9298086850338686091310) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1044959917650018318) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 5903633724897170210836) (lf 2089207) (lf 2089207))) (node (node (lf 6509830169) (lf 1089632) (lf 6509830169) (lf 6509830169)) (node (lf 33539064504365) (lf 139650460008506) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556769312) (lf 1022424878559035428) (lf 193520556769312) (lf 193520556769312)) (node (lf 16980582641) (lf 7674539171474529533974) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1253509) (lf 3178821) (lf 6936804522011184791584) (lf 1253509)) (node (lf 26941055082509) (lf 1135033558861054054) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 927853679062138956) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 7674512144379207122956) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 3375473) (lf 7969849220534656024624) (lf 9731956877)) (node (lf 11216124826914795126824) (lf 102266124582956) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040714383) (lf 131948912345184) (lf 16040714383) (lf 16040714383)) (node (lf 974899) (lf 7305586271203111387150) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 1080958476085460999) (lf 14564139161) (lf 14564139161)) (node (lf 12819259543) (lf 837768493180338228) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769431) (lf 1022401787874983958) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 6125039689778361270292) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1351717) (lf 16644087928) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 1135009369001033786) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 124809335062566) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260681) (lf 990888685111476246) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 7969714100451206758426) (lf 1335429)) (node (lf 127005338427555) (lf 113258758176846) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161633475) (lf 14362001492) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 1022424880169648188) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3293521) (lf 990906277968871456) (lf 13624270987)) (node (lf 103915460010125) (lf 13825064990) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 981897974504915022) (lf 14698537163) (lf 14698537163)) (node (lf 8523751535) (lf 7674566187574735667212) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 3416479) (lf 7969876248729490063420) (lf 14161207443)) (node (lf 3959840787) (lf 1144008871808598060) (lf 3959840787) (lf 3959840787)) (node (lf 941365585509941392) (lf 1022421578413490188) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224480056518695862450) (lf 7969714093854136991758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093861901) (lf 98962757812231) (lf 4093861901) (lf 4093861901)) (node (lf 16711622825) (lf 98962489638964) (lf 16711622825) (lf 16711622825)) (node (lf 1558312547386998810) (lf 1022418280818081818) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2072701) (lf 990888684977258516) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3309863) (lf 990895282449776666) (lf 303109)) (node (lf 11879653543) (lf 136348368306260) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 14630518874) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129196200) (lf 124809335308356) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891648401540) (lf 3391835) (lf 7010609514903689986084) (lf 918828891648401540)) (node (lf 34637770711055) (lf 113256409186334) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 1117010363385823316) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 7969840193544191967244) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256524826167014998022) (lf 102263641554974) (lf 7969930297422576746566) (lf 10256524826167014998022)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 1022408384407977998) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 7969840194643703595022) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870935) (lf 13691297868) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648939) (lf 9372062981116543303732) (lf 103916399648939) (lf 103916399648939)) (node (lf 16913244364) (lf 1022421579755667488) (lf 16913244364) (lf 16913244364)) (node (lf 1720444884832141374) (lf 990900779605344276) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 204817) (lf 3277113) (lf 990882088712699936) (lf 204817)) (node (lf 12550774955) (lf 131948912312325) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 16912449636) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 6493893502061884063756) (lf 1941731) (lf 1941731))) (node (node (lf 927837190347636870) (lf 3506533) (lf 990910676418101286) (lf 927837190347636870)) (node (lf 7010555477762724118670) (lf 131948912312350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 1080981565830103126) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057660081) (lf 7010429358823966933006) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825475609) (lf 810742499852582956) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 95664223191086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1022407285298987028) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 5903651739295679725588) (lf 2039929) (lf 2039929))) (node (node (lf 10805772432) (lf 1089636) (lf 10805772432) (lf 10805772432)) (node (lf 68723570860077) (lf 963872580610719802) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 1022435873675477028) (lf 843875) (lf 843875)) (node (lf 17047716080) (lf 6493974572352735019030) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 1384593) (lf 3342661) (lf 8560118000500578123808) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1135043454465704056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 112156897607756) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 5903633720499123699724) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 3482023) (lf 990910677089189936) (lf 10805715085)) (node (lf 97318524526761) (lf 11543412780) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434573) (lf 1135033558256894048) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395718072385586) (lf 6125012664882062114830) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6107160603) (lf 11677319173) (lf 6107160603) (lf 6107160603)) (node (lf 16577454231) (lf 112162266251316) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769369) (lf 1022408384944848918) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238745) (lf 7010483405318030360596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 1130506872374657072) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244301) (lf 7969840199041750106134) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 990906277297782806) (lf 548869)) (node (lf 774711505958748292) (lf 927853682484691020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819325103) (lf 136353133035596) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 124809335144496) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3293511) (lf 8560136014899087638560) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 95663954444318) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 8855401037858544992332) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 6789095450437302304780) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3252619) (lf 990895284463042616) (lf 14027202705)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192721) (lf 1022395190134030348) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007219) (lf 7305604285601620901902) (lf 2007219) (lf 2007219))) (node (node (lf 102264984453258) (lf 95664222879751) (lf 102264984453258) (lf 102264984453258)) (node (lf 1107989974287171734) (lf 12080382004) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136903762043081) (lf 1022425977131155478) (lf 136903762043081) (lf 136903762043081)) (node (lf 16711884985) (lf 8560009907512451268628) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1597575) (lf 3244321) (lf 990882088310046746) (lf 1597575)) (node (lf 2751782949) (lf 1144027563976278094) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 16107044948) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 124809335242812) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3020038157) (lf 3473749) (lf 6936723459416915230756) (lf 3020038157)) (node (lf 8707709976289488486564) (lf 819230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 113256409333838) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 6789140486433576091660) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704425491) (lf 3359103) (lf 990910677894496316) (lf 5704425491)) (node (lf 1532083) (lf 102266258800686) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 124809334849548) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 6936723447322287325198) (lf 8389566565) (lf 8389566565))) (node (node (lf 1279039888104259596) (lf 1144013270325116980) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1531963) (lf 9150548929844295155764) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 1022431474957811738) (lf 14832853147) (lf 14832853147)) (node (lf 14020088513050675347516) (lf 8560117993903508357140) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1613957) (lf 3457327) (lf 990900780007997466) (lf 1613957)) (node (lf 15637749925) (lf 1035945571099918422) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 138553095848026) (lf 118211393167559) (lf 118211393167559)) (node (lf 1007725) (lf 138003474858054) (lf 1007725) (lf 1007725))) (node (node (lf 43433863667727) (lf 3318163) (lf 7674728330355460833316) (lf 43433863667727)) (node (lf 105015240155307) (lf 6443139102) (lf 105015240155307) (lf 105015240155307)) (node (lf 130305886822541) (lf 131948912312404) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 990899679556829196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429659287) (lf 112159246352414) (lf 8560262142076933308496) (lf 14429659287)) (node (lf 103915996995733) (lf 918829987132964910) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486509076) (lf 1022424877082640398) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 990899679691046926) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551816850933027127310) (lf 688135) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (node (lf 139652608213198) (lf 124809335013408) (lf 139652608213198) (lf 139652608213198)) (node (lf 2089199) (lf 5903651740395191353366) (lf 2089199) (lf 2089199)))) (node (node (node (lf 598057) (lf 3440955) (lf 8560036935707285307424) (lf 598057)) (node (lf 12550758563) (lf 139647037456480) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 139653412798566) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 6051198665889813790732) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 3211625) (lf 7010609521500759752752) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 1144046255204073502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448519) (lf 9150666042126304673878) (lf 14027448519) (lf 14027448519)) (node (lf 8892402629997261095088) (lf 5682272792713718054926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393367) (lf 918828890909671468) (lf 12416393367) (lf 12416393367)) (node (lf 12416606359) (lf 981880382990008366) (lf 12416606359) (lf 12416606359)) (node (lf 16577650887) (lf 1022424877485293588) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 7010456383720266088468) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2617548835) (lf 15435874311) (lf 2617548835) (lf 2617548835)) (node (lf 8389107757) (lf 963872581550260282) (lf 8389107757) (lf 8389107757)) (node (lf 64328208785445) (lf 1022418281623388198) (lf 64328208785445) (lf 64328208785445)) (node (lf 3416479) (lf 7674566193072293806102) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 6493974574551758274586) (lf 548875)) (node (lf 1368103) (lf 112156897542151) (lf 1368103) (lf 1368103)) (node (lf 139650796044462) (lf 119860592590926) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755045) (lf 1022424879901212728) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812062219) (lf 3457357) (lf 8560145022098342395936) (lf 1812062219)) (node (lf 103915460059277) (lf 98962757812254) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521091) (lf 1144026463994642508) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 990876589812301836) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 3449251) (lf 990906279579484216) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 927836086876094508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901350691461164236816) (lf 1022405085738827788) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023603) (lf 6125039686479826386958) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 837768495663366196) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1405189058262892584) (lf 136351522422836) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 136354006220952) (lf 138003474464790) (lf 136354006220952) (lf 136354006220952)) (node (lf 1040507) (lf 7231862348601457147924) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3260709) (lf 7010555466210603302938) (lf 1335443)) (node (lf 3288670245) (lf 8926265428) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115943860034904068) (lf 14362083414) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751488355205353373736) (lf 936853182742134846) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 95117487743115) (lf 3424599) (lf 7231916400593078714404) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 16912449566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12248998395249496195084) (lf 9298194954321929224270) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194343) (lf 990883186882166796) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 3473791) (lf 1044956072580546622) (lf 99516071190675)) (node (lf 12550824083) (lf 113261375242286) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1022399588314824718) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 6936768483318561112078) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454295) (lf 927843786745823290) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665754) (lf 1080962874132398132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698504347) (lf 1044959918455324698) (lf 14698504347) (lf 14698504347)) (node (lf 16980484285) (lf 990895282047123476) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 581639) (lf 3309873) (lf 8560262112390119358490) (lf 581639)) (node (lf 8560118009301034123428) (lf 1035947769988956250) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023109831) (lf 16107044960) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 138003474939984) (lf 909387) (lf 909387))) (node (node (lf 81605370723245044590043142) (lf 3473761) (lf 990888686185218086) (lf 81605370723245044590043142)) (node (lf 105015240155279) (lf 136347495596062) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 136347495727188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194345) (lf 8560262104693537964044) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910037) (lf 9060515870) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 927837186387722286) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788950) (lf 1022435872199081998) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2040055) (lf 990910674807488526) (lf 2040055) (lf 2040055))) (node (node (lf 6509830175) (lf 14630821978) (lf 6509830175) (lf 6509830175)) (node (lf 9224218816401005428890) (lf 131953878499386) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17047404750) (lf 1022413883442593828) (lf 17047404750) (lf 17047404750)) (node (lf 17114833145) (lf 6936669408524805292054) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1384583) (lf 3195197) (lf 7674638256163890004000) (lf 1384583)) (node (lf 26941055131685) (lf 1080990361923141637) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047159881) (lf 138555109113976) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 6936642381429482881036) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 3359083) (lf 7969840213335401267248) (lf 3288604689)) (node (lf 62125695688721) (lf 810742497637990444) (lf 62125695688721) (lf 62125695688721)) (node (lf 13893198023) (lf 1144034160576036954) (lf 13893198023) (lf 13893198023)) (node (lf 958515) (lf 6789077437138304417806) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 94567060471852) (lf 14563877013) (lf 14563877013)) (node (lf 12416508055) (lf 9298239972726016966702) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 1022435872601735188) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 990876590349172756) (lf 16712130777) (lf 16712130777))) (node (node (lf 11476983971) (lf 16107044871) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 102261293056058) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 936839988602601510) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 6789194535126662774806) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 7231844337501482516506) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 963883579015348302) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161584323) (lf 136353267253326) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1022435875017654328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3457359) (lf 7674737335355692335136) (lf 13624254603)) (node (lf 103915728511117) (lf 102261024309278) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 8855473095452583051340) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 6789122472035066576908) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 3219847) (lf 7969849227131725791292) (lf 14161191059)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1022418279878557708) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859795) (lf 7010483402019495477262) (lf 1859795) (lf 1859795))) (node (node (lf 4093911067) (lf 98964972666932) (lf 4093911067) (lf 4093911067)) (node (lf 12416622761) (lf 918833286473154612) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 7010510426915794632724) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3211559) (lf 7010609509406131847194) (lf 1089541)) (node (lf 7046832169) (lf 6711574535) (lf 7046832169) (lf 7046832169)) (node (lf 112163609419908) (lf 136353804124246) (lf 112163609419908) (lf 112163609419908)) (node (lf 1117024664621465800) (lf 1022425980218163268) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 774698310208405636) (lf 3277145) (lf 7969822192339821985828) (lf 774698310208405636)) (node (lf 34637904994343) (lf 981896874993221662) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 117654455763028) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 990893082486964236) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966046916740) (lf 94567060045854) (lf 990906280384790596) (lf 98966046916740)) (node (lf 33538930286613) (lf 11677728814) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 1022405085873045518) (lf 14698569923) (lf 14698569923)) (node (lf 16980549813) (lf 7305739393590442262542) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121431) (lf 102263507681338) (lf 34636831121431) (lf 34636831121431)) (node (lf 105016045559987) (lf 1144013269855141940) (lf 105016045559987) (lf 105016045559987)) (node (lf 16913244378) (lf 1022418281220735008) (lf 16913244378) (lf 16913244378)) (node (lf 2089087) (lf 7969876226739257507860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3178809) (lf 6789140497428692369440) (lf 1630343)) (node (lf 3959808043) (lf 9060515936) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489772093574) (lf 15435874404) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1044959922616074328) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 3391845) (lf 990895283255083046) (lf 927820697673220230)) (node (lf 96218744414351) (lf 119853479051294) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 1135043453861691476) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 5903624714399380570126) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214797333) (lf 136348502523934) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 963865983540953134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384967) (lf 1022399588717477908) (lf 14564384967) (lf 14564384967)) (node (lf 16577781975) (lf 6789077440436839301140) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830161) (lf 786439) (lf 6509830161) (lf 6509830161)) (node (lf 4094124085) (lf 927843783457488954) (lf 4094124085) (lf 4094124085)) (node (lf 193520556703776) (lf 1022425978070679588) (lf 193520556703776) (lf 193520556703776)) (node (lf 139654890193136) (lf 7969687076654419230742) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1384581) (lf 3195205) (lf 7674674284960909033504) (lf 1384581)) (node (lf 33538393350157) (lf 1144040758250029158) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 927853680135880780) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 7969660049559096819724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 3408241) (lf 990896383437815856) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 8043618180232095678508) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781587041621250719886) (lf 139646433263712) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811091) (lf 7674521152677973508110) (lf 811091) (lf 811091))) (node (node (lf 7969822190145161576596) (lf 1116987274514333740) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12013854871) (lf 837768493448773684) (lf 12013854871) (lf 12013854871)) (node (lf 53332287332425) (lf 1130488178931875862) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712114409) (lf 6493974571253223391252) (lf 16712114409) (lf 16712114409))) (node (node (lf 55528894308389) (lf 16643981319) (lf 55528894308389) (lf 55528894308389)) (node (lf 138551150198964) (lf 1144016568389992506) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798886) (lf 1044959919260631078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293449) (lf 7674674279463350894614) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 990879889286758426) (lf 1597573)) (node (lf 15503515811) (lf 1035941172919189582) (lf 15503515811) (lf 15503515811)) (node (lf 8338874188302428700867) (lf 14630469716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 1022425979681292348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3342673) (lf 8560226086891635212320) (lf 11476885643)) (node (lf 130304812884133) (lf 688158) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 113256140800078) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 7969714092754625363980) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 3441021) (lf 990899682778054716) (lf 12013756563)) (node (lf 1482931) (lf 1080958476085919788) (lf 1482931) (lf 1482931)) (node (lf 8855378520966094717072) (lf 1022424876948422668) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 990879888481452046) (lf 2007157) (lf 2007157))) (node (node (lf 2214764557) (lf 1035926879268028468) (lf 2214764557) (lf 2214764557)) (node (lf 16711622809) (lf 98962758074420) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388194831515674) (lf 1022420479841370138) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 6936804515414115024916) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 565253) (lf 3375405) (lf 8560136011600552755226) (lf 565253)) (node (lf 12416524455) (lf 138547391594580) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 14630551642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579047833768) (lf 1044959921273897028) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171471) (lf 3440987) (lf 7674692301558441803812) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1080977167783411742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 119853210615892) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 990895281510252556) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 245765) (lf 8560226107782356140102) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 136351119769646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 1022413881966198798) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 990895281644470286) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696870927) (lf 13825064965) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399648923) (lf 112162668904506) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698602703) (lf 1022424878290599968) (lf 14698602703) (lf 14698602703)) (node (lf 1720444884832075838) (lf 990906277163565076) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 335889) (lf 3309881) (lf 8560027928508030550048) (lf 335889)) (node (lf 11611234443) (lf 131948912312327) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 17046683748) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 7674485122781442850828) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 3359079) (lf 6936804530807277813808) (lf 1187857)) (node (lf 8781505959783715651750) (lf 126450683117598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551566) (lf 1117010363385938006) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175145169) (lf 7231790287708884205582) (lf 16175145169) (lf 16175145169))) (node (node (lf 5972959257) (lf 11543085061) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 1080959575597416494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022408384810631188) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295513) (lf 6125012668180596998164) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319064) (lf 819207) (lf 1319064) (lf 1319064)) (node (lf 8389107771) (lf 981886979388637242) (lf 8389107771) (lf 8389107771)) (node (lf 1892579) (lf 124809335046180) (lf 1892579) (lf 1892579)) (node (lf 17047683312) (lf 6789122477532624715798) (lf 17047683312) (lf 17047683312)))) (node (node (node (lf 1646737) (lf 3162439) (lf 7010609512704666730528) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1144050653854679160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 1035940071327039564) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 990874390789013516) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3359091) (lf 1044956071641022512) (lf 11879456909)) (node (lf 97318524526737) (lf 117659287601196) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412361) (lf 1144052852273938528) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 6493947546356924235790) (lf 2023669) (lf 2023669))) (node (node (lf 6107389979) (lf 11678031918) (lf 6107389979) (lf 6107389979)) (node (lf 855785096216887446) (lf 113261777895476) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103971162662587912732344344) (lf 1022413882503069718) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 7231844334202947633172) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414894044227608580) (lf 17046683653) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 34638576082975) (lf 119860458373196) (lf 34638576082975) (lf 34638576082975)) (node (lf 135805324288167) (lf 1022424879364341808) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162383) (lf 990895282181341206) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 990910675344359446) (lf 286727)) (node (lf 810740302977712260) (lf 112159246417996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 17114325179) (lf 138552156323916) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 138003474677808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3342663) (lf 7674701306558673305632) (lf 1138699)) (node (lf 97318390292621) (lf 1080959575597105182) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 9150548943038434689100) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 6936669403027247153164) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 8560136028093227171896) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 136350985551916) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 1022398488668962828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 7674539167076483022862) (lf 2056439) (lf 2056439))) (node (node (lf 119857170497674) (lf 1080959575597105157) (lf 119857170497674) (lf 119857170497674)) (node (lf 1107989973884518550) (lf 12080414772) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136903762043033) (lf 1022431474689376278) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 6493992585651732906004) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3178789) (lf 7010510430214329516058) (lf 1204363)) (node (lf 3288670247) (lf 1144027564110495822) (lf 3288670247) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 16643981396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 138003474776124) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167521805) (lf 3490133) (lf 7969741127546529169444) (lf 5167521805)) (node (lf 8707655931444491223180) (lf 15435874334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1144027563506270286) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 6936714439023520940044) (lf 8523735119) (lf 8523735119))) (node (node (lf 5704458261) (lf 3383707) (lf 1044956072446328892) (lf 5704458261)) (node (lf 1466531) (lf 837765194913890350) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 138003474382860) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 7305658328797149446158) (lf 8389566549) (lf 8389566549))) (node (node (lf 1279055281669750804) (lf 1144013270459334708) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 34638710399003) (lf 981883681524891700) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510733439131) (lf 1022435873004388378) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549853) (lf 7010609506107596963860) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 122887) (lf 3178801) (lf 7969930273233320935450) (lf 122887)) (node (lf 12416589993) (lf 119855827910746) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 139652607492186) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 1044959921408114758) (lf 893003) (lf 893003))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 990910676283883556) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 6711574558) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 138546787385428) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992464) (lf 990900779068473356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429642899) (lf 113258757996574) (lf 1044956073788506192) (lf 14429642899)) (node (lf 103916265447589) (lf 918829987938271278) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022425976594284558) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 990900779202691086) (lf 17114800375) (lf 17114800375))) (node (node (lf 1318945) (lf 1106004) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029098) (lf 12483035194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14631485646) (lf 138003474546720) (lf 14631485646) (lf 14631485646)) (node (lf 17114718399) (lf 6125012669280108625942) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 6789194540624220913696) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 126452763508836) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 136355548954736) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 6124985642184786214924) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 3228009) (lf 7231970450385677025328) (lf 2214731789)) (node (lf 1450033) (lf 95669054717996) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 9298276023513268551766) (lf 114912858267791) (lf 114912858267791)) (node (lf 974965) (lf 5903633721598635327502) (lf 974965) (lf 974965))) (node (node (lf 14563877015) (lf 94566926155820) (lf 14563877015) (lf 14563877015)) (node (lf 12819308711) (lf 9298140893534214635566) (lf 12819308711) (lf 12819308711)) (node (lf 14430036119) (lf 1022425976996937748) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466033208) (lf 7231817312605183361044) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (node (lf 11658900734477227950124) (lf 8855401027962940342330) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 107598678076773038304280644) (lf 1022420480646676518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3449251) (lf 7969714098252183502870) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 6789122479731647971354) (lf 286739)) (node (lf 10846892702916925472774) (lf 1035940073407561804) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294659) (lf 13825212494) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 1022425979412856888) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 3490125) (lf 7674728328156437577760) (lf 9597722763)) (node (lf 103915728511141) (lf 1080962874132037662) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521035) (lf 1035940071327170636) (lf 6107521035) (lf 6107521035)) (node (lf 16175177901) (lf 6051252709085342334988) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 3473785) (lf 990910677626060856) (lf 10134659219)) (node (lf 1080961229026328720) (lf 963864884029325356) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595533) (lf 1022407284762116108) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 12080685108) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289616048152) (lf 138550545711156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 1044959918186889238) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007707) (lf 7674584206371291693076) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3309861) (lf 990888685379911706) (lf 1597587)) (node (lf 3825541157) (lf 6443139079) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 14362116182) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803303) (lf 1022431477373730878) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112709673787531) (lf 3473751) (lf 8560081973902582349860) (lf 112709673787531)) (node (lf 1433647) (lf 17046683678) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386380) (lf 9298276019115222040654) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114734831) (lf 6936768482219049484300) (lf 17114734831) (lf 17114734831))) (node (node (lf 810731505810817156) (lf 3506559) (lf 990900782826569796) (lf 810731505810817156)) (node (lf 1482805) (lf 11677630510) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1130485979371716622) (lf 14698602707) (lf 14698602707)) (node (lf 7852433461) (lf 7674638246268285353998) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022454287) (lf 927843786880041018) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550600218) (lf 1116991671688233012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224362949183415074970) (lf 1022407286104293408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980353213) (lf 8560136008302017871892) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1171591) (lf 3326257) (lf 1044956070164627482) (lf 1171591)) (node (lf 1400875) (lf 1080983766262743130) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 16643981408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1044959922079203408) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 3490145) (lf 8560081975002093977638) (lf 113811198713999)) (node (lf 131404458762415) (lf 117654455762974) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 1080990361923141716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194321) (lf 1044956069225103372) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214797335) (lf 126452897726494) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 927837187193028654) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 124809334865934) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 1044956069359321102) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528793625) (lf 14630838362) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 1022418281489170468) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114833137) (lf 7010456384819777716246) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1646727) (lf 3350935) (lf 990888685782564896) (lf 1646727)) (node (lf 26941055131661) (lf 1080990363332509798) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512069) (lf 139654620758136) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 7010429357724455305228) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 3457387) (lf 990895283926171696) (lf 5436088337)) (node (lf 62125695672337) (lf 9150395803058917769260) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893197967) (lf 1080983764853358682) (lf 13893197967) (lf 13893197967)) (node (lf 974947) (lf 6936651389728249266190) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 94566926286892) (lf 12416458905) (lf 12416458905)) (node (lf 16577405095) (lf 9298276001523035996206) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348821) (lf 124809334915092) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130745) (lf 8559982885914686996500) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013887651) (lf 16107233392) (lf 12013887651) (lf 12013887651)) (node (lf 139100905971885) (lf 1035930175722487866) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 1022431475763118118) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 6936768487716607623190) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 7305631313796454940698) (lf 1138821)) (node (lf 11745435815) (lf 113258758144078) (lf 11745435815) (lf 11745435815)) (node (lf 13624729795) (lf 138552290541646) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 124809335210040) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403045515) (lf 3211601) (lf 990900780410650656) (lf 10403045515)) (node (lf 130304812916909) (lf 102261292744734) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 9150621000632472748108) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 6936696424625011425292) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3375485) (lf 990896384243122236) (lf 10403111059)) (node (lf 3959857203) (lf 981879283478380588) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 1022420478901846028) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 7305631307199385174030) (lf 1859763) (lf 1859763))) (node (node (lf 1812111373) (lf 981883683739484212) (lf 1812111373) (lf 1812111373)) (node (lf 12416622745) (lf 927840485727911988) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547387064394) (lf 1022408385213284378) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2056411) (lf 6789194534027151147028) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3227943) (lf 7674692296060883664922) (lf 106501)) (node (lf 7046897705) (lf 126452763508820) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 1022431477776384068) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 918813498284261508) (lf 3342681) (lf 990893084097576996) (lf 918813498284261508)) (node (lf 26941189316623) (lf 1080976068271767582) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1035945568885194836) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 7010609501709550452748) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966248267908) (lf 95666571690014) (lf 8560226106682844512324) (lf 98966248267908)) (node (lf 31339638464533) (lf 11677761582) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1130491476929937422) (lf 14698569875) (lf 14698569875)) (node (lf 138555110105268) (lf 7674674275065304383502) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 34636831121423) (lf 1080966174076698682) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559979) (lf 9150620987438333214772) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553297944780) (lf 1022420480244023328) (lf 138553297944780) (lf 138553297944780)) (node (lf 1720444884832141422) (lf 990899680093700116) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 139271) (lf 3211577) (lf 6936714450018637217824) (lf 139271)) (node (lf 11745468587) (lf 126450683084807) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489704943750) (lf 16107044964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 127558584336488) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 3424613) (lf 990896382766727206) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 1080983764853276702) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 1144050653250650196) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177937) (lf 6124985643284297842702) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825410069) (lf 139646903238686) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 981880382318870574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667287) (lf 1022401787740766228) (lf 16577667287) (lf 16577667287)) (node (lf 2023655) (lf 7969669061156398088212) (lf 2023655) (lf 2023655))) (node (node (lf 10625756950164884619280) (lf 1106016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570860085) (lf 927843784531230778) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 936838889090973732) (lf 1859683) (lf 1859683)) (node (lf 139654890193136) (lf 990876590483390486) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1646725) (lf 3260741) (lf 7969822190140798730272) (lf 1646725)) (node (lf 33538124849165) (lf 1135039056419192944) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 963882476215369804) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 990873291277369356) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 3441009) (lf 7969876242132420296752) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 112161729380396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 1080990361923141728) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 990874390923231246) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 9150422829054728552500) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769429) (lf 1022405086409916438) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114393) (lf 6789122476433113088020) (lf 16712114393) (lf 16712114393))) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150198956) (lf 113263388508236) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563297027211302) (lf 1022418282294476848) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326217) (lf 8560117995003019984918) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8560009910810986151962) (lf 1138823)) (node (lf 15503581351) (lf 1035941173053407310) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 786516) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1022431477239513148) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3375445) (lf 990910676015448096) (lf 13624369291)) (node (lf 130303739076749) (lf 14362001438) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504387) (lf 1117005965339295822) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 990879888347234316) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 3473789) (lf 990900782289698876) (lf 14161240211)) (node (lf 12550840499) (lf 8855473077860397006892) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360118928) (lf 1022425976460066828) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8389599349) (lf 8560009904213916385294) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093911061) (lf 1080962875541815348) (lf 4093911061) (lf 4093911061)) (node (lf 136901614280873) (lf 1116991671688134708) (lf 136901614280873) (lf 136901614280873)) (node (lf 12765696388194831515674) (lf 1130506870898262042) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 7674674278363839266836) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1155205) (lf 3440941) (lf 7969849208440028119066) (lf 1155205)) (node (lf 15637749927) (lf 139647037456468) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 126458467762266) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621220008) (lf 1022431477910601798) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 25840603766799) (lf 3473755) (lf 7969840206738331500580) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 1117005965339246622) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 1117012562409111636) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 8560136003903971360780) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 1089566) (lf 990910678565584966) (lf 10256777027746147745798)) (node (lf 93091568025198314593222676) (lf 138550143057966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623812) (lf 1022418280012775438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147479) (lf 8560136005003482988558) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696838159) (lf 13825515598) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114554583) (lf 1022425977802244128) (lf 17114554583) (lf 17114554583)) (node (lf 14093884496544902529086) (lf 990910675210141716) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598033) (lf 3326265) (lf 6789149504627947126816) (lf 598033)) (node (lf 11745452195) (lf 131950455947360) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 131956831289446) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 990869992742436876) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 3424615) (lf 7010591507102250238000) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 136347495727134) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920480632667160590) (lf 1144031961552814166) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175145137) (lf 7305577264003856629774) (lf 16175145137) (lf 16175145137))) (node (node (lf 5973155865) (lf 11543814188) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 8486466139891008454702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1022413882368851988) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440164409) (lf 6493947549655459119124) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1319056) (lf 1106020) (lf 1319056) (lf 1319056)) (node (lf 4094074925) (lf 102261024522298) (lf 4094074925) (lf 4094074925)) (node (lf 1859779) (lf 138003474579492) (lf 1859779) (lf 1859779)) (node (lf 16913465584) (lf 6936696430122569564182) (lf 16913465584) (lf 16913465584)))) (node (node (node (lf 1384601) (lf 3211591) (lf 7674692299359418548256) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 11543085086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 1117004865827668044) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 5903651734897633214476) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3391859) (lf 7010609525898806263864) (lf 14026940557)) (node (lf 132503030849709) (lf 119858310889516) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192783) (lf 1117019159478976612) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 6789095451536813932558) (lf 2056437) (lf 2056437))) (node (node (lf 50031738740763) (lf 11678048302) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974287270054) (lf 12080283700) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103972048106303450790821912) (lf 1022418280549646358) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641107641) (lf 7674566191972782178324) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705583) (lf 13690994764) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 1022425978875985968) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 7969849206241004863510) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p40549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316c3438b02a54b0bfc951c6b305c14a668ab87270c8e1e722cfc3af2532167a950c38706fe045c0b28148a53f49f42d786750a6e14d412e825900654a760e685d4a5370cb41959230a53321ac43888c2a52f17548cad195117122b648688aca52b0414042529390e221aa470c8fb11c14a462268602924b249443087b98f1a1ee437983aaa51f23242e9528da332245a945c6c905ce0b72944c79102fe166a943c08306254a169108674a507246c46452258f32102435e86750b5a128424f9225079d22464938890a41b176c90652818e821a843db527f81ee0352912c32b244949f633587150b5d49ee21c85f2a4bb233c92e5279848e0e8a93bc567070d49d67d8819f211549ce28784f4a467124426451518f32453c1e6915106560cb491952718d161f72937c7f300cd453e3cc867304ca099c8a74859920a2162936c2450c792176462885ca4d714ac2a652698bfe18ea3f5c7eb0f6d23be34d87b68caf23bc32b52678d1e499624d9252a40f14d401947e58fca24623f5c78f124a24a43f587e5122e22ec90386470f4548563c784890d0a4852931c2610ce949869188674a4bf249c45c525d8f1e166c2cc864d24451ef63c687bca4b71e6413381830799496603e808103b5495e22681dea4ab1a9c3de52458d62474a467c78b124a24a43f587e5122e22ec92247e98fd2233a8b1c79922c547e603391f9072549162cd85990c8e1bac3ce51598ade15322c6c79922b1162634392450f6d0c3e2c480810b190c2e187807b0615494e3588674a4a3127424c8032a49f1e343ce920f249b1e343a086a10f71492e124863a8bef176c2fb52498bba1adc22687550c0d491e2489216a48b483c3d152438bba178411048ed8fd623b432b47a58f4a490632b8917124e23b291fc68f23ba0a9417f8220a47b1fa4460523b8f1a48e43ce9181922e1fac45c8925230148e624586a70f1a1b9c37587b70a3e165a91bc91b117548ce2509232a46b027c0c09233893e00ca918c497092600ca917c7b70a3f147c45d522d805e061a915c71b2453027c20d811f0065489e1f6869305494896196803291bf237c49552238de21eda910c5df0bc200ca90fc7430f6d223647d888ca43b1b2490dc919123623d290cd15311e5485e34a91d2a42b24a43f288bb124a1fac48b879d0dd6165a909c78d0f71484613082e0a41f47fc49248df921a237a906c4390bed22be47088fb115d482e07e8310a413195c45f88fb11dd46368c687bea40f1e3c2cb86eb0f41481632486550d960acc26e47b78f1a1eda901c8b9124e2222900c8b923ff249c48b484591f621128fec0db01b2009c03c8148a3f70e4403391f990b61fce47887f2a3ef0ca438d811b070147d6208845086bf010c11c81e7040d0d561aa870506bd47ce08081e2816b00fc14a80b4a3e30454089871aa3df0c7c1e351ed8eb205228f5c31d070104be020831d065204ba8f4c0410e6604da0efc75703bd479e2a885570e35428608f85ab0a71427684e90a108d6426284ec46d08d2427284ac45f08d242528f2c04102d60212300c5dd0c0219d28f1c1e7040947861ac83550e66091431d51df80a6095c12c8220a3bb08ec11c82a4a3b713b420b844ea3b307b4134514da29a475c22a845309ca104426451d788de11c4264514d89da45328eac2350462419c1489054a3a71e6412d8674a3a31adc2488674a0a308ac1189050a39f014c11e8084a39b044409751cb84660e2a8e4c185030e0f0c8e3c5ad0ce94716088816b025d470e12b86952383125433a51a9845a002c000827103f246a417851bf8aca158438d51bd88e2139429051bb8dba148a8dcc05508ea02128dbc295062546d62ee87950e9e1c6a8d9c29b235546c68d580b70d2a0a928d7c0fb03b146b623f87830dba18f28d5c03f016946a64248829922a20a28d3c16f03c121f6489887c90c7218c48d8820a34b1fac48b87a4a3471e2c43088690fd61fa448b88c10b32166c37586470f4946861fe80c5038909fe0fb83df04fd467e23f8084911721943d289170fd6218447e83ab0ca61bea432c6430c921bec1d5883f9202243443247e7821e04d213fc4250e5602a42ec85ed11ae1f9c41f888b04fe1954258519d80f2162a8cdc5270ade152a8ccc92710c1465e8bb85d0a32b249c463451f8fca24a228cc51900fa147a8c9c4f92323121c257427f8d1209fa8c7c78d07fe1aa412a87bd231b45ac1d751618bb21cb43419160a3170c7c1ae51898ade17428c3c811120a1ffa8c2c7590e35460e3cb84950b5d46063c686a709161edc3788596a2ff1e4c34884950f661c0c2d7517d8f1a10040bc83d904a60eba8bdc17f076545e6192871aa2ef454c4635175840202128b9c7290d0e0f843cf51718f320c941e3516f8f5e1f6a8b6c78d0f761ef437386410f3d459e3c6817922ce1fac48b87a10dce1bb43dd83ad22d724a48b4c91b10c5459e3c68861124a0eb437987ba84ff02a413f5165862e0eaa8b1c32504c20f1a8b0c1f70bd9457e27c85d0a2bb1e3445c88bb0fd61f9448b89290f3a19043db515b839a174a8acc3250791455e3c785290b2d4556208846f0861454e4938924a2a316bc38c83cca29f16bc29a85370065077e2ee86b9043e181a0eec1dd00f2077a8a6c41708ad452e243843909b118de03c807f062518d631a80830c6d) (ReplayFast.packedGroup 6 0x23ae02891fc91cf154485048dd81fa46da1d7c791075d179e2ec85e68be7176c2f941fb807607ea0fcc03b03f110a601e8428884f00f4213442b807a10aa055c037015504fe024813e827b012409e41418092050209dc049027504ae01c812a818f011c06340cb808e032a064c0470191033602380cc8423012c10842138096084a107c04b041d10b601e842c83fb00ec0fe42158096085221ec04d087910fe026843e8877013421d47bb8f1a1eea2fac5db0be9206648d88189143246c45048d5923623523fac9270fe9234649388dc9153249c454481f924e207a43bc8f110ed20e64788838905b23c4416480191e22002441c8f11105220648288e6906f241441b4811920a2042438c9051101210e4388842903b21c440e48a791a2229a447c8d1111d208e46888229037234440d465791f6195a474c8fb11f1235e486890a90a7243442948a3921a228a43dc90d11ad21be437887a918b21bc47548b790de22da44ec86f1139221e437888690eb2314474484d918a213241dc8c5107520be462882e8fc324543f0486d922a21d2419c91510d91fde48988328df7240c37d47f591fa1bea033c7f700cd1fbe3fa80668fdb1fbc03347e38fda019a00ac7e300291f863f08014a65f1094340872b0962028c15581f30bd946361ff86a90f1a05f412a918c90d721ac4388931242522ee200817f075a1be43c683af0caa1bcc32792131252246c45d859ca4ab1e3492a43ab8f220eaa1d9c79107650eb63c883ac87631e441d8479d8f161e723d1c78b0f45166e3c7859a8b2f1e3c2cb45998f1e16622cec78f0b3917a62ec85e88bd717642f545ed8bb217b213fc68904fd4c6e02a931aa633013c98c527f809e49fa96ec5dd25b94a9612b92a4a3db01448f640b581fa02d28fac05523e9489e12d9226a65b1a9c90f51ef8f3247ba8edc05523b5478e11c91e2a38b01048e251cd808247328d6c24b235946ce04891b28443014c110445380aa114a22bc05508ad114602a8450889f0154227445580aa1152102c04304090f3e3cc83ce8b5f1e5c2d7517f8b6245fa05cc03f017102de01f80b683e317840f8441d8bbe107209ac041026904c6020813081af013c06b40db809e036a303c5dd0c0d1f9e02087e6829301440a440d9809e0362069c04f01a5035602780d4817700fc05d4133808204ca09bc041026d18162ee86048c07177430142038086080a105c0430415081e02182068413010c104442f808a10ba219c045086510c60228430886b011421a43c78f320f1a1e4c79907910f2e3cc83ca879b1e641e651738f1645ca3d9c7930f65138e02784e28047010c01152e78d1e4b9a93ec79724f9490e0299242a2ab01148aa409b81a6026404d8674a65716940c4532998d22cfc1748b088833114c2ef84190e3539ee73d8f53032e3f12993c71b02424c82992c66d04ce099438d93238a6214cc01953218cda19ac0509220a63f00bc01384a2a63b1a842fa44e381f2138c98c531b882e114298cc09b01a94c5e130840505c14c56027805305bd4bbe2ee821f25dd09ee34181f704f54a463a586b10bba18bc94847bf8d4a1d043df53138bc219b410382a6a623121c27c84dca6130e74984530f9d823ec40ce908aa61b05c40f1530b83220674746530987360212011c06d0046081a983cef91cb2065c76a5301884a4c02982d01d1fd206e478e5303803e00840c353019f6e410c0cb8ec4a5ff2ab40e68c50a5d321ac43892e890c31e2c43052fda2a6234a941c67f0e4a09541ff92fc92334a0c48c52fd8d5244663c59118a5f71c9433f879f8f161e7a97cc5dd25dd4bde12d82a6a5eb02a474f484191f62102979c48b22ad4bc60cb8d90a2cb40347ba81971d251e863c587a09ee709548b24e91a0163a440cb8f72a5df18bc3a492dca5db0a1433a51ff8a56166288cc79f124b47fc4925111a222446244ac8fb112944462f19110a5d73a1c74b819720213a1e0c8819d1d0d469626889ba90c3469443052e992624932973c03f00860bfc12b82a6a5cb1ccc972483f907e1bea972c04100860c741cc835aa5c707dc6e852e1844a37d296fc07100ea0c2296ec6ad0c0922e645c8927118e1742901d20309554b6e192837ea5b30e641fc48d991f6236296bc7950f320b3420647f1920a1fc403352d58a164abe9578066a5a72a041ff8a90a563019c95881f8a5a30d7c1c14d798e4a19fc2ec835b06b207cc1e885e90f3e35d646b890d123934ce16482209a5f35d46998567035a34ba6bac1b3035e159c6ba4d379b2634dc2b381b91af14b3e458880d9226203295ec16f257923fe48d88ff0df5285626b854914294b369668af307ae2baa966c3db07c22dc2402c91510094b2e0ad91faa593042c09e52c790b2212a962c05100a60e1a961c72d1203243448086faa58315ac2e247fd92261ff246fc7410d42237c2b552bf8e821a8427a88df886e1efc46f85f2915f1d142a588af0be5225e44b87f9922a1fe295ec10101094aee028805307054ae60818084a56f1e5c2da52b5913e1502959c06703f64ac641487ee8fe7019c3f988b4a55f4abc3f8458388d205742e785831167143445992af920a2262956c30701094aae2548c00a5531e641fb482b920a20aa460c1730109062e3a1852b0b3223044688869125e0ebc32787be8313062c0138188a54f)) (q (ReplayFast.packedGroup 6 0x51cc9848445186d51ce248868d0a1e337e03e80fd099a10442184ba3873a143c358868d0dca091c02a849110c62e8c2238445010a03f421884cc97470e641fd8ba30cfe30ba5d1cba30e4a51cc3ce4ba399be2e8c394924ea91b0b3407b8308a8e7245c8a992811871218e022803f09990ebe1fe82552342218c1d7534ba8e616842d2934b29261ebc3d387990fba0c943a6948ca9274d2c3ed549187ca1a1c3d1548f8f320c7c399948d879a19b438d548b8f320c948c2548982da04daa43c25b079551861929460a90b0cb41e654838ade04a4a40c5270a8151fe07d80baa8fb1adc33a547b8122061aa3cc097030d51de35492129e2b06e478a547582520cea9a5d475269631042d29470a8eb16d42d085a50f821f243ef8799064a51b41e7866d04b61c6c39983f8a2b30c941c048a98ade22a48ac5473a6963102a38c7af28d951be1f293598e4e4d62a36c32528d7101c1e454698ade174aa33c68128215196276856aa8c701e41885461880a517e13083cea8bb1224258545b8252150aa29d26f28a55166967857ea8af1cec3dd5455823e14e40158186a8a722d42bf4ce59196174a65cd453197215dc67254538ae615bc6695451a64a0f1aa27c21f070d5136075850d112f225c055544b822e0522454c5d31152231aa24c6f10c9a165aa23c18920254d561cc9354a88b24bc49087bd0f761904373879ca8870fac5c5544188022f329a5d443247a24bc9a58c6b0b2a1724a2085caa88750546125441a502317c22681df285e2ceaa19c8c3247a4a4c4979432a87f01e4098543d82460e241ac543b8d6e1d542268602a873120431f543783ee1cb42f4543588061eeaa19c4010f7a1eec32786f3076550be201942ea8630f5c481542f8d521ef29aac31d26a950b63ba8602a8571c9c3d0542182f616629a5d42118d21f346338c4d184a14a42bb934aa8530e241c054278e7a2402a12c3270441508e18e839906ad50863cd85950b69507e12b82a8a83b095c170541b84ae19d2a0cc17f0761505e33f8687163950560bd94138a521662a08c4250bd9503e18f932523dd50361de871aa817494433a5409909621641c95407914224a2a02d3250799500e3288596a803023c01953ff8d0e1e720c5c17d03154e1e3949386a7fb233c3dd51fd8d5647f29fdc17f0766195494453f987c61ca43d042bf818a1aac15f4fff835a06c47ff53f78fea245a9fac7f10ffd4fce04193f180fe164a8acc52722b14fbe38f9344a7db19cc15453eb8916031435584dca7d312442e353e780f64f9603f81daa50b060c0c083c3250948ae3e387c32456474a9f1d2010b354f8696382f8a7bf01e429153dd863e0d629edc3b903114f1e14e8674a6231a9c92a84f9278e4c429ecc727268a48048d853d787d61eca9eac31707614f4e12983aea7a31afc33a53cf8a4e14fa9e6c7430ade1eec8bb85d2a7970f942c44915880224529e4c25b078d4f1e0db85d4a78b0c7c38d53c38e4e15bc3d093c19232174a9dfc46b046e4abe9578508a77b48f449787baa7771cec38f915ca7731f943ce53b78cfe1c943ce53b58132036a9d9c25b23dd4ec604991aaa75f07fc152539b8a524e6a9d6c81b03514eae39387430ade4ea69d185d2a74f05dc1e7515da2ba165c323864d0f3a483c3db539b8e4e4d5c8ae859712524e6a9d2d16b0f7521c64388898a747232446387e522a64e863ce939f8c821eda9ced1530b2e4e6e32687b6a733182421b8602a72f48f42cc5395a41e1e7a9c9c6b90c05229e4538920a7231044227538fa68a13e4999d33312412296340856f0e56149c212853f09562234452538d8d6a1d3c23984810c054e2e35a874f0c0e180c11f863ea71324843ce538787c61e7a9c2c72726894e0e213886f00cd4e0604d84f4a6ff34cc3b188d191a2241a9bec8ff12514af621292bca6f7025c06953798fca24229bbc4870f494dd60178450a6e705cc2c953718e4218343b2536f84b60f329b6c56f251f4d5c947536b8a9622b445e5369909a1fba9b3c16b02654d9604b80daa6c747c409953618fde213417b535f8c1a49ee340927aa57b4af48d8535d925248dc8d8535ba4021e7a9acc6870f3d4d2e0e6817b26954d5e91b87e51ee54d563998358a6a704fc9a8c80d0fc54d3e04b927ea69b025c06a534b8b324d268ca85d2a68f229c46d53458d0a1e729a1d2010f41243627c890ca6831a14998933fa4021e7299ed28d075d4cee07c80d8a67315dc2e853378206076a99ac1af0ba94cce3f485d0a66314ac24485968f4b1e2c12a83dd0f494c7611991faa593092431c52bf8916165a95ec53f2543228c45e529f8e4615dc3b152998fde213417c527b884a179a91fc5730ec5489612a83b2a40b092431e51ff81ee03628fec2510cad47562088452a36f15c43b151b18912455a46fc78d11bd45ee3c692be9af31e2c6bc514d8f2e4a7a8a5c2612449167e3c8859e9a6f1aac902488b8f16222a04dc04f013522be2ed88ae9a5f34bc69b45898f161622850d2c52541062e3c8818a9ee71e2c94c4e8780a648fa432c03f2361191632288648b0703bc2c14d338e8a49ea493c0552299246e11b91d4922b0f748b349138f2245ea486c6a32295242e2ed931c8f7f1e343df4905833e3a1a481c7911ee523f602492c891f7014c69948f9848e4af2478c78d23fd) (q (ReplayFast.packedGroup 6 0x91c3e484910fb21e4c33a82c5151a2e9e03e846f06120a1c2664a8d89221f243ec8a8d174e337a546c491124e132422384308b07124428786b10f06092c2c184f508ea18ec28784910d62160c27a84750f061b7c02c844d089217ec2ff8a8ca89b038c070906ca56f05ac1a483a2a1ef02340644f8d81de03947874edd88d2118c87b4e3f902204ea5d1c039007a00ec7c64b77807200f476e4a8d89221ac43e4868d151a10343cc8675076e0f0c3ec917f0b912a3628784910d6213d402a87c90d1a218c16f826304be19c40198329151a1c6c29b85c8951b143c3468491292a1f622c1c6b109e2160c1b388e38eae181a2c1c7830f92016434684910d622e8a02cc4910d1a143c2ee87150e1201643c1824b0c7611d495b40598b06143c34686b10d821b942ef849111c6016471f489b88d2393a02cc4d509220d9c47184f1289a091c2f084a501fa2bb4546875b1136012c8d380591aa637247278de101ca0574234803b293d0166025846d045618ac4408875113201646e08dd91a96057401d80e10fdd0166284805b00b2523244dcdcb1bde37d469d823108d20394315850910ea226a546c5e1048e2bb407e849109e21f2402a836710c6129426a87d916ee23e4042814b151a372c6f78df51a7600ec1188469008e5232546c701048e177424884f10f921f6438b8b7701fa0154384870f0832525c2618863010a052c2f08aed094a13540258a8d1aa638f47278de101ca00f4232949f844a4aba546c04b0922218c123805501fa1f243ec8b77010a11b41158a8c96ef1244222949f23ad2a3612387c90bc22bb42ee87d906d201541b387090e2e1c3c38084a509aa02040a5816b02de0e5c20c949709861ebc5bb8039291a370471b8dd91b0e352c70f81b30bc60ce4546548da55e03940778d34a89b091c2f084a51c9237c472a822b08d635340728509113220dc8ea8aed1bb64b5e0f28212a3ab177c71fc4cd08de10c2471c367048e19b438b849110c6129426a84f5009e03dc166948d0f92034c206937b04d6009c043808f079a0fb41f4828f234e1f643ad839d261204cc22c88e31a46370c0ce8d6c91c75284a51822b0c56238c43e87f70426004c0f2843d1ba9160e287868d0922218c25286b10d8217bc2c184f5009e1f248ea87170cda1c5438492b70dca091c1b380f7059a5234069840d26f609ac043808f079a0fb48d387d92612116496b94a1294617c46df8e3f289a347aa51cdef1a2251346d854a19b92393c694944d8b9e513296bce411be217c472a52b78f921e0c125863b06d211ec2b594a10991475628784910d62160c27a87c90bde1a3446f86e50f062e8e5d1917b8f261f62828c18902412e8e12587830cea026416b80d300fa18ea46fc0f7059a4b5c04d45838bde143c34684910d621b045d1854723aa132446f94a30eb61f4c3e887830dca160c95b8674958f20bc3f745f78f2e17222c1c4910bde151c8ea84cd01fa0d9c12384c9086e129426a83fb0bbe17842298aed0102116427885c903c216941b494a50e8a2b1c82885db09aa4bfc07785830b9e142439388991102314c350924d22f6493c496867f11c218b411585f6958f36946e08e371bb2393c6c381ad0bc62b642b78ac6a0a336c46de8dc920a236bc6bb8d35009600f42f1815301ca529e3f788750c5952966a68e491c7237c472a8d891b86011c072803d0456053c95754a38d1a143c24885ef1746151c8ea84c90f9252863ec949f8b6217225dac56f0ae6309a46fc68d0a1e12442f78ba30a8e475426684c90d6219b404987c9174e237c1cc87d9176a46ac03e8cde976b19b434682870dca11d466f48df8d1a143c24885ef1746151c8ea84cd0d62527c46f8bb50f060b14372549f80f601e407e83a30f061b925dac68d0a1e12442f78ba30a8e475426686b111be1e0c37282471769237e346850f092217bc5d1854723aa132435887c9174e19b43ec8cdf11be11d43724ba78f4e1de43ec4ba38bde1a3428786b117462e9c372824b08ea18eaa4ec07901a551ce83790fb0b9e43e266fc79306d60d848df9472974f143c346849119be1f245d351d588de4752a4cc8d712552e9e5d187d90f26091c02a850f0d1a124443186b106c2237c1cb8735010a11bc8eb84cd0f5e2e9c33a82c5176b0a1c1844ba78d1a143c248886300aa021423784cd0bc219b4576835d0262009c08891ab079a2e8617f840c96eb07940fc4aed8522081246fc36906c20dac3ec87930bde0d9c12386df0a1e1a3424884a509aa0fec36083a30102052c0b5816f28e6111ca4a94970b621ebc21884cd237e1784336820709e22bb417f840d079a05dc46f8b751ac6386c7118e1f1b0236dc6a0853d0b9e06cc5624b7595de2dd462c861b0c322bc45bbcd5d1a5635946b5804b01ca00f49574b7595e235942f18d5a95e30ce40cf8dae95df35c419c8de091bf1c5446f8bbb176a2e845d8860d0aee395246fc5db11be49344949237171a18345ce9413174d2bb638a85db07f60c248d5840501225264a4d8aed07b22ddc5ba949d16f12bb62ed8aef15e22bb4a4ec60d11bd526e1ea83df15e552666b18e1b1c46387c6c08db71b3a14f42e781ad1589525e2238491292552563d3949388621322a39c79300aa10648ea87a709912e8e02a850f0d1a124443186b10fa61f443c186e51746) (ReplayFast.packedGroup 6 0x4dc6b7461597e2177430a8c5f13da27a462b918f1cae183c308826b1b8a074c0ea92991c0a0a5430b95a0a31f27a44f68bf104d618243c095a305360a546e28e511bba38140e981d50b9e08b494c8e4b08b2119407f8523097a38ea30acbf10bba18545e48bcb0cee182c72b87810c3f1a6c6e28e510b9e4864940461597e2198c33686150c121e0c3c095850c3e568c14d82951bba38146e28e511c2e173c72580ff08fe148404284eb047e353c16f8df3026e0adc59183371add27960e68a9c8c3f1774037806d0c71185638487011cae18545f787890c2f3714692819d032635bc8e28da88c2b0f442ee826b052a187c4ec89dd170e315430a86171b8a38140e981d50fe2212c178862187fe4ba4481461f8c16187c3108dc52b5205dc2ee89e513c2074c0ea87f11096463c1788e04ab5319ac38a85dd0b5e30fc0be8da8ab4f0fbc2ee8c4f0f5e1f4c6248c4b189a182c72b8b852b0a307c09b95a5825235baad1cdc51cae1e0cad04bf194ba2fc2ad0c7090e022fbc3c49585026e567e692819d1add2fc638487012b022fc40f1959dab0a1e22acdc5df2b3311e4218558b9b9e178c7064bf1ab024c325f7cdc51a4a06740c98d6f2ade36a25f6c60b1cad2976ac5816f00e2078a52bc5dd17de2fb43058bf094a717745298a570c162972a77c0ff29dd075e3f881d6ab2f4da4178559582e602141238243054d564e07f851aab23090c103558f8a7a2e6aac6cdb51b5e0cdc6ac558bab02469aac4c1112b0f024491055858bba560e040807f0c71560603d810101f64c4aabfc48b0b3555f623f86e12af70414290482588ea2092a2cc3a30eb6516409f47f38fe615f2438c8710a0d49a632c866105c1209611f926883af20940eb54c3a3da530aabcc1e7040555de07e91aa951b14ac54655758eae0e02ab9c32b04ca0f1a5a1c50109fe2d0aab8c695055555be0b691ccaa531c84a94542d8e9250b438d556d81fa0414266556b8ede1de438d55158aee1ceca8a85d28db71b6c3698674aad3040498654f782de53daa8cd519120d559e2bb928eaacb1d341c0515d8e8614ac8ae5395a72a1eda699c5db1a65558e0b18148aac31c642d085ab229e0f3a99cc79d24024afa8cad1952671557e39f85732abb1e749bc8762aab7101c1e7533589fe122c34e86790f3a247c48b8921112a497c3f484dd266a166aa72c23129c95566910954ca6ff1a742ed861326fd555e2d59150aaab1d34aa655538c3a1d8aaa8c21d006547462ee91d0aa9f107c2f3554d8f3245e2aa5d1532501552618e8759070121263fc884891a31d8c46885f2aa8f0c8c8f8835caa8b235c47b554391b222fa46dc4b1111f223c46d5541848a082aa9fc47b086954f621c932d125a225426c553ba47a24843d155398b821462a9bc7950ea6532aa9ac69b0cf61404363553384a60eaaa98c60905ce1b22a97c7570e355486a90892caa570c7ca95552d892a496c26884c901fe46aaa95d18b06ae05ac09848d591aa23d25d3cba7125554a630e85e6aa4f2354484552582e24cdaa91c2ad055207fc12e8032aa4323a4364551f8e161e22a8ec13923d5546e3a6839923d554668a987b6aa2f1ca41eb879eaa2b45dc3db551382da162aa07c799281d486690c86c6aa231c9c3ce477b8232046c3b8c77b0ee21c6aa87c33703f1543608d81190e35542e04780f3235602dca5980d32a13124435f94e6aa0f03d40ec5505a9fa1f8aa81c53d021604aa269c6590cce1332265c4d30cbe132aa80c4c7097219d2a7fc32b04ca0f3243cc169026120be4178878a9fb1fdc10782af01a553ee01b80eb0fc553e63308673099d53de3c183a283eb07d4215414180ca018426b81bf0876050440bc887102d53d629e840f084d0bd63f7884d05e95396025803b03ca539410887f7104e1f8c30f81faa9e701fc2c854f1820a148aa77c4bf0a4553b607f8520a9d7020c03f858aa8c701fca3154e98276003c1074b158cb2199c2674b0f962a15dc2b98b0e962b2c4c2b78b14a9cf1a54a0d54e58076185430592b2a9c7203447e54e1810601ec29054df821e04c2a6ec10127ca0c42a6dc0fb2619487633c921ca9b311843f8549f863a527aa6bc7570d72087c30254d58cbe19cc15254d38d261cd43d954d1896a130433a4385845e00ec024815124dd0df61c2870d06f9533e0ac810b0a9204faa66c11d0e35532e18e871a83d707ac1034353848a00b48f88353040d53262a3858aa98f044409854c586e20d9438d54c386ea1c6aa60c4bb085d52fe04880b6a97b02740c354bb901a04faa5cc329006552de04480ca9c7f38fc3ff54b58aaa113aa59c08f01e603523dcd15323321ee2a58c7170e120e0aa57c791295e195c433892d0f7152be37786f7295b484ca55d16b075552a604994a581fe02daa51c241040d487690e879ca8fb4944a3e54a184860812a4fc74d06fd525e08091a6a91b06cc0a790f7021a1ffc408813c802349bc0338813110e04fc008843a99bf033c2064ba791ae1d92546c73f0ae6152a46fc7f5120d160e37983aa80b30164346850f0d62160c37288df0a1e1ac434685830dca1f2402c849110c613d402a8a8d0ef21dbc66f8ba70f3217dc206844506064c225d3c055048e124433a82c5174e0d848df8418951b143c358868d0b061b9402c8a8d19bf0dac1b392dc951b)))) (q (q (ReplayFast.packedGroup 6 0x19b42ee85df08e2114ca7782ab0552010c12181052b2a32dc042450b8d261854331866d0bba17842ef850b08a2020c8ea82a92c0208841b394b3283958062ee85df0a16115cada87090e2e49da6aecde7033e3572afdc08f01ad57e6a5982dea3ab1c542ee85df0a161144380808300fa01dc02a86930c2a1ecc38486630cd619b438b8793062257841ae829123aa57e4afd80d5012e5802afdc2e5080a0da49959326abf30b2c1b6932714a716942d9450b8d261c0430a87b30cda1c5c2ee85e10bbe142c8ee8367078e294cafd87dd0b864cac22995f92bc22bb41ae55fb8d2619b430a91dd0bc217741b382210cc613c4a0e4a538c2a36dc6ac81991b221c5c33686150d260d9c1e3870126561eca285c4d500aa185428595fb14a55806afc95ff9b6e3434afec19b1b2157e64828d632bef06846834a538fba294cafc95ef2bee57c46b855f7848e1c2438b95fd1ac606840ca8d072bee355aafec46b01de00e40aa819d033e064468b8de71b3a03f411594bf0fe2129444c8506abf701543ee95f92b4257d2afcc2470e121c5c6db8d59034606646868d912bef00fc07e80910622488408b840b070d142e26a861504d613c4ad08df52be6142cafa8dc31b9235646e08db31b6234d40ac803901e21b1402592e8abeb57b4af785cf033e388aaf9d09d2bde11ac2348e548a17294c6fa95f30a16370c6ac8dc11b6636c469a8159007203c436292e88a17142caf755f39b92142c7274df5abe638241138df4abe708d41158de28a1703bc52d803902aa1fc444c850b2be21b140cf8df8abe3067c7144a538096294c6fa4a5b81de35b46b88d5f2be2057452986c51096296c3f855a188e65682af8c0ef1ae2357c36282f8abdf387c0cf8d6aabdb35b42e78d6aabd705cc2398592abd336f40c88da0abcf37040c88da4abcb359c2a48d54abc701ec03c83a2abc3020404183a2abbf392c670c6c51c0933662ee8cd919c6187467041d781da075aaeec61318a956060389580abb705a409b55d9875a069c40d8868abaf182c6334ccd999a182c6684c7b98fe31f43068c7aabab182c6304bb98bba309c610860d18452ede5db8bb30c162ee2ae9c111026957468e6806b231d573e2f18bb2ab9b1ff406355218cee5482ac8d5911895572e23b95a2ab2318346244cf38bba092c31d808107452d6e2f0959093db27b4678861d19ed27b6306861319e521468cc88508c2b2d6c4f686150bba3124625860d2b992d6e4f686150eb617743498b5b0c7611fc23d87af0cd613246248bff183e109471d4b5b8c2a1d6c2ee86350f9e08fc12585dd13da0fb41f783d10e121c5c5c28c4b178e314c18b837f07f649344949169075a05e45514a5d804e02da4f6c6150eb617744f68b5b08fa29749f8863aab8f178c6de55c586be52c2adec14f027938ce43b881294bb1ebc1f785e113da2d6c23e86150eb6164c03f8207061e151c0b981670296522452e86931cae385c2ef8431174619ac2ee826b046e38cc26882951b8a56f4adf850f08a257142338d852b8638126c2c04d00923612ae2c2371c6a37f402684612b8703b494c4e33a62619b4291851b0dc6135415380b70122023c6e28e051b52362c6a780ed29192d6e4f686150eb60fbc5ad8081010611fc1d195c296b718545ad85772b8d2d6e34983ef13da4c4c30a95c52b8e15ccae595cd196a56ccae6876100fe01d42ef84310cc619b4adf83050f5e385c71d8e05239e090c1b48df31bba38cc16e85e3056a2d6aae6c7af1cad572e4f686150eb657262ee86dd0c69571e3d78e50ab8b177c218875b0bba1784103863b2b8a38e46ed8e550bc63082ae2c7af0ae617743ad863b1cae1d8470b8cb5074632de0b295b2996b177465b860d1969297634983ef13da4c4c30a875b0bba178452e930d03c6020403f816302d2081c31d87af2b6639442b98577196e2e6465a860d17d956ce38487150bba177c2b584e508a127b630a875b07de177434995b314ba27b4ac0930d03c6020403f863b2b871ebc72b95c19ca21d8470b55b3ab6618543ad83ef0cc61a4c3d795b71cae56fc372829517dd56feade85dd18be183462b55bd8bba184c30e8c54ab77073455455b98e121c5c2ee85e10442102c1c055b78bba120431d807f049608fc2c88559296156d63e487dcab671ebcad8cdc52b5f392c2e78e508c2b1ebc30a55ad8bc256ae1228206a5434a842a055a99b7a14f46e155a789d652caad2c52b0b31568e2ef8430a62701c403d80ff020a4c4aac4d5891b6121d643a87eeab4317742ef855508a556262f88dbea5d30adc17a52bb897611dc21749f583ba2aac0bc81cd1b21187e0e68aaa8c2b569c1f7869304d6185436087d303ba187c18282230bba371470281d303aa0be463089f513e23164425929910b2183c1c88e570496385a90cc7090e2e4aea8c7c0412b11187e5c685e1040e177430f863b010204dcad28c268c3f198c33585df0c3e10c42198477099e0a54372461f9cae38ec6ee85e318b1185630a861e97db37846b883371c3127b6038807303c5187e2ee863518c231645f68c668c2b569c1f785dd0f9a185401f807100e6078c4f589ff13b6278c5f786770c16187a30ac6930f9a569c1f683ef0c29185e0b581368c2b2fc42ee8615172231746328c6b0c16395cad187830536561470b8ddd066e) (q (ReplayFast.packedGroup 6 0xaa2285c5030d2618542858bb903ba370c6de87170bc21c0401e8465176e0cbc1ab83590402010c57691af02024f960b481e2a35f177431a8db51b6e3724686815f046e1d840cd8d91022204c40358161244235dc04b80491a6a037c8fc4bb78bc22edc0ee8db51b6e0cd41998d591b5e46b65d78206976f2edc8d6958127c946b65db87dd2bb619b42f08207055603f40f181632b7246b25dbc5dd0c6a36d45db8dc8a35b177431a91af176e46b46e44bb78bba1d845db51af9ac2386429e958b17392ee628585030c2a17742f086df060a1b8c18382ff04422ee48d6c1e302c652c284ed09d1ac60ccc6ad509d866a0cdc6e84bb98bc217741108db51b8636f46e48dc1213a36c40af803d046e1d840258bb915da081c686832f01d647e26aac85b071d2ee66db8db50e2e1c046d783570666573a285c5030d261c0430a87b30cc619b42ee826b05520a942858baf20a236d46e18dbd1b66057c01e8d5508ca08cc3608bb90dca370431d80f108ea4a640268dbe97731b7425f8dc90ec22ee26aacdb51b86177431a8dc91aaa1d8425f8bb9977230142128c58a0a305a48d74d558bba18d46da8dc31b6637246e086c50ec2319a5d7c07f040204da285c6930cda185415285030e021c5c2f08359040e01ec03f81e31b6a36dc6ac95a9066a2dfa281c6930c2a19b42ee826b13ea140c8d6824b0c6a18ec36086df00fa1164240847508f6578415482a50696583c2858baf1b8236cc6e18dbf1ab236c40788159009a089c17a82af056e34d465bc08f01a52ebe28585030bba092c31d84810e021a4c30a86352bc219b436f82a506960aa403e807700de1f3c5d787b297af387c2e78e22975f1c2438b96130122488408b961b070d142e38a85030bba092c31d87010d26185431a95e10cda1b7c152834b055201f403b806f0f661c5c1b68cb706ce023c1e390508a071a4c33686150e021ecc4fa86630bba17842858bd70a063a1c8ee8aed196e1b9407c808f106312fc05b45038d2619b430a87010f6627d45d78db717ae142c6d885030dc612fc07f82a5297e2d6c1a5862d9aaa3642281c6930cda185438087b313ea2ebc6e4822b00962f5c01f850b0d82198c13586e51b82091c148830708d636bcb0c81e51b7a178c0fd8827106220a43fb88c510de084c31685f11b7e015428194bf231e12946ac842d2bd656a2281c0551b7a00ec6db8d912c2a02142398dc3189215ec2bb87ed0a0610b2b0ac16b1aab06646ac4baf97ae1a4c38086150cda1ecc4fa850b0cc617742f0826b1aaa5854372824705220c1c7438baeac3752fc2d280590b9558662ef9610ac2f08c41158dca958f2b1c0fe5595807a00ec6e952c188d6119c71b4baf8bbe2ebc0b5961107460cbca6392c103a60754b0b81951b2a3694aca8d96ac2f374470f8de72b2b00ec118846b00964ac60f292b0a5831774aca8dd11bce386c96085e32bd633c42f88e1ca583374470f8de71c4600ec11880ef08d6012c0f2815d25612ebe3e787090e2a1c5c2ee85df0e020d74b0995e1074652fc0b981650b620e1c02c845125812eae2ee8baf175218345d556158cda1b8c25f80ff054a52fc5ad834b2c27584c0cf81951aad584e6b181911b39355630a8e29033e06546b88dad19ef05aca634bd78d26185433682ab13ea2d6c1a5960c94af039c0778d2093eb05bc0f1810101f60aa2285c6930e0218543d987090cda1c5c2ef850b19ee0a94155824701fa0c446aa816b2c22584c2d884bf0fba04c42058111021e0f1c1c382cb17ae295c4fa8ce897af198c33584f50e2e19b41e38db71b9236fc6d78dbd1b2234d46dd8dc10bc60e9c26b8bd6ac271a4c38086150f6619b467b82ab0a160a941238d5502d603f4b0155bf804e04c24fad5bf13ea2f3ab08c4c30865355638b85df0e020d74af083a302e6059466c8cdb898610ba66cc7090e2a15acb0896131ace35c46aa8d651ada356c2a485e319b233743098cdaac271c54384856b033e38a470e8d811c36388c2a4853d196b32d465d56118e2a1c04384856b0e2e0d746db8d591b7e36bc6bb95a91b86152419c8b9899ef1a4c38086150f662d6c1a58cf72c1a12fc28c85b30b821f72b07c039007a359267bcb5b0696185467b82912c1b5824b05d5f71a2e06746b155f7833e57dab04cdb71ab257c60d18d0c99ef2d6c1a582430086142c34987010c2a1ecc38a866d0e2e09ac1548cf700a60d9c1b68cb7078e03cc0479051816e48842d8905099ef17745368dc91b8236fc6d88db30be21b1462f4a6d9bea1774af78d5d009657c46b38d711abe17c422e86c514da33dcb03c1d32b8557c602580ef00720554af8846b033e37e43629298996f198c2ee85e104420d9ca0e461f803e01a405b450b8d261c0430a87b30cda32dc285861f054a58161a58b5a8c3f1a4c30a87010f6632dc285816b00820154336824707460d2c155918f01fa021430f8310ac072974098461f88de11cc38b866d079a198c2ee85df0fba102cb01845709e21704172836d0c3d580e23784730e2e19b41e684450b7e159ca59861f8c3e36dc6e48dbb1aee36f469a8d911b5e178c0df83a7152d187e52b96012b7e187ab00ce4f0b9e395252bca5719d338a40ca8dac94af1c5c33683cd14ae565470d8d9d1ba2178c0be8ce8ab2b06546d08d9523ab178c6244cb780aa) (ReplayFast.packedGroup 6 0x8cc1c9845908ea11fc42d8dbf1b820134078926e87cf32041488db30c2a36dc3498701024a1f4c3d987090bc209ac3cd8609046a320c6da878907ce2eac1038d5901060cd4a778b8b10671b146e043e79b6a36dc3ad87170e020cbc6ae8359072605b442a8857177204c440688331aee042408883e71b2205e409d4c8599020a4434987010c2a537c3d94c8387322d6a640c6150d26049433682a92b9e0e64349866d0c2a0aa41738d0d1b6e1c0409287cd0fa61c2433587150e2e17741ac8ce31b861e2430492c908ea11ec23f8dbf1b7a370426684a91bce04e42a4856b190632246408c850d3254849404ce382da338a6aec7170e0235741ac8db502a2379e5dc8d769abb0d2c3c28d5902b2370a664c613199135060a6810b0275325e3058c9699b34b0471e84631c9d2e76b0b92e11bc12b1e00781f894b70ce45ba462dac1e38a46e88d631c36379c70f9617258205542f1804b03ca03bc95945038dbe18d20bac15d02aa35b2092c503024a18b4563817514b62e740fe4cb781e632da0fec6930c2a177c38087b3086209acb09891b177235040ca8e291c36360466c8467009253bc36081fc9a8336b46d08d731b32119c02481fd0d821b14a778da499b338a46fc8d811c3e4b04362804903f92eae2f091ac973b296c38b861502ea177c34987010f662b1c218862d024a140c14883572c26246c5ce94890fce38a46ce8dd11c36360471185e3035a29b63b08ade94b705d431681250a061a4c38086150f6619b41548b9d113336740c98d1682eb1854336869302ea2264155824105512266349866d0c2a05d48ee822300fe01ec03685df0e021ecc56384310c5a04940e38bb30cc617741358091297e463c91084a5097e583c08b85931756090437295ef1aba57ccafa80ef0096296c0aa87f11132141c26a845114d92eae33685dd0bbe0a9418287dd19b2114c2e1845082eb1a4c38086150f66140c0ba8069175652fc2d89302975701ac01086930e02185433687170bc20aac67c820682eb1a4c38086150a0619b438b85e1249605d403c80fd2b5105d634986150a06492c2ef87010f662b1c218862d024a071c3368bb3010a052c6a08091231e488408b8175061e151ca5f84bf0522565438b870106ae463c4cd8e0b213a2eaa4cdd4bf097e463c0cf899b1ae211ac6b54bab9c52358c70d8d811c3e08dc2338bab009203bc3f181cd29c535060a586930c2a140c2ef8701158e10c431681250cda2ecc38b85e10556081c1978359022205b491080972bd64fc47148e1b1a2e388c6a0846d046e00f40738761008e47e29f8c1a11a5234746918d0508da08dc9f855eb9c16068468a4bb3808600fc1554ac78c5a049428186930e0218543d9806f00ee01f4040808308b22b1c5d955a98556081ca638358958f492c13595a91c52382c11b815b2bd60a4404894bf231e374491084c3097e583c84e81171c36387c6c085e301de012456355eba98e582aad4d24b033e266ca6395f6a7e300f43b0804701c247e24cdc7170e0209ac14894bf231e0d5c6ad84c3097e583c6b88d611ad6359411783330bc6056c077899b158d492e33687170bc21c0415482a5231e56a25d9c459010201f431681250a061a4c38086150f6619b413596131236056c5d982a929be492c0ca8dad1b32368411b80ed007a580c25f8bb91b4a4fc46b9524b82b6116403e807700de38a46fc8e1b046e03b401e924b016e488425f810f1c3e36049f8c6c500924a62925c0812b7d355693787611aa92ece30a81252c26020431685030d261c043d98717173a36740c98d1705220d5c09b4b9d9236584c38b85df0e0206840ca8d0b1b5a0a44b0883571b2a3684a4483330bc6369c3b08bb28c5b049428186930e0218543d9866d0e2e177413586350d821b7c15482a529be56b412283590c7601bc22c8475231e18b448dce0b032a366a316c50b009a07f60fe82331bf206546cc450b9c3a06546d141fd82b6142c0ca8df903fa386a285c15b1b3236840fec03d2b8504962ee862d27e2492c28186930e02185428593f10cda1c5c316882f06b2573c15580fd261a36d46ac81572b1a36bc2ef95991b7a09ac6e4891b0bc607f45ce830f0b26209c092854702ce203409f8d76ab9f1784a5153f18d261c0430a850b0c5a20bc38b850306b219b42f082a527e2081a417c16d0b2518b634987010c2a142c281866d0e2e178403e8081010620bc31682a9054a02dc103802719f304c41ac462d8106020403e85e124b236dc3168aed2c123434671c131022257f2316cdb70cda1c5c38082ab06ae52fca44862c905f142c23e84730902116404185df0d261c0430a95990a0619ac38b85e1094a13346718359040e49646de8dbf2b1a36bc2078dc904d6246c2f181fd105e10a2671c5df0d261c0430a850b2b3219ac23e84cd0902020c28186630e2e1784a448bb906ae2bb437287090e2e56d41c04cd181e2038c6a5450b8a061a4c38086150f661c2438a85dd0bc2177c28594df086201f4040808308f611bcae788fb0866130c0f18db51b8637246d88dbf2c121d842f88bb919a233e42b5856f19c5573e2ef850b0866177c34987010c2a1ecc28584310106140c384866d0e2e178426182ab040e46be8d78358ab530d6410354df8cda177cb0882a8a35f0e045dcc16129bd2ede828816923e6))) (q (ReplayFast.packedGroup 6 0xdc47f78061021200bca818803101a533c09d90e9037211d46e98f2c8a13088c016820686e3088c6fc8dfb0a1243741b683712cb514262848229045e432c1af90aaacaf1294a7ac0fb016d1426111810f29ea0d54016811906b20814135802f2cae43c4b0490e721ba1ccc1978f99022e40ac0a185092cab064483445098452432c41290e9044659540108019010a18fc44b80f502061b047578f2d21d6135c28454f5a9ea088c6fc8dfb06da1d5cb2dd0cb0236089485554f5a9ea43c4b2bc22b046e432c1b690dca9eb0cbc0878f9900ca01841118109004e37e46fd96572a1a1ccca7a863aacb303547965657821e046437e837106b1595603280610212009ca7ac07d08ea11fc240847b21d243ac87690e70a7a04ac403887729ea594e25284a9016e3aba08dc11b005a59461a18206ac9f06cc0d78fef022e40aab26c53d085e439ab25c41108de10bab24c4790b15591e22e843aac8b05c4a834ad98bc62b62b21c85d1029590604480df01910deea86814886e70dcc1bd871aac7f37e46fd81b32c7b542c796563b811e03cc05b5639821e0522b1bc36b06c21c6a4abc95912ae0212b1ac1111cc1536602694d8ac671ccc18f91e6ac6300640108084ac5f005c00f8084a3d347a4098562da3e204c21a1c34d06861c6ab15c07900fa164ab14d50d2b1d52d623e84e52969589e09991e9a3d247c2b12c74b0e92114ab11c04d081e4e0a8ddc47f23755886125863aac3f0d249b3561d86924712b0dc093012a19d2b0bc5592be9585623e81672c1f15642c5560988f610c2abcc2392af1580e26b80c8abfb06e487b443d881e17c421e55f7811212a405555f582ce512aaf9c0f32355225e01f80fb0109142623180e50952022444b8508abdf11f429155c588b6103c21d842710da21faa69c3ef29a50b4620a8432858f0b1c168867490e7116403e887329ea129405b55a98a9204f2140c273015509e613c86490501563e0b385590291561e02595218fde538e42e838aa5c3012c23085f10fde084e41d8212a58301f403d84310062081a8eac563023605228d6c4ef2631467e117838aa33b00ac06b4e6182da04c26e9c4f1089d358e03e919c975f17245d5c5cd093616ba5d4c2210052034a578c4f126990016441926f000a10ea482c34f0ef20e8a44cc105233d185601e846524dd142e04680c687cf0d3c30b4175920a39840ca8e6c824b1cd410340238d2617842ee87170cda1c2430a8023004e05d4316850b021e266c1a581250552537c1c141fd913206840ca8d0a824b142c34986150046009c0ba862d0cda266c1a58baf02220f9c09287d30bba02dc148807d0c7207f24cdc2a5055603f405b450b8d261854011802702ea18b409287010e2e142c3c283588c5b19b42f08c81016e01ec07e82070549142e3498615024a142c0118175004e1a4c3808615024a1f4c384866d0bba02dc03e807b01fa18e496082a48a174d54640417580460f9c34987010c2a04943e987b30a16584c0ba87830f0a320c33682ab098612fc0e3862d235a374c4cd8af1025237445eb85e31985266eaf691d51ab518b6380871706ba18b46b895ed1ab635942f18ba88c5b067c5d54175822e00843ad866d17661c2438b85dd0bc21c041ac8c81098602cc25f960f25c20a945f894df0c5a1e04ac292c9049246e40ba84591b0a266c6b18bab9c36388c5eb958e9337067c6b08d6b1ab608bc5d5462d84d6266c31654dfa3ba23ec1c052e18e2e1c041ac95c48a171a4c38086150f6616c4011802107ce04943e687d30cda2ecc33587170bbe044428592e10f0a5664a44816d06ae0804a6f84bf08fa0aa4ab68084a9bf1c5c380948906ae08040b6866d176619ac26680b3010a16142e4548d9892182c62552e18e121c043c483990c2d38c671885cf1c5d142e5dc87090e2a1c5c2ee87010f061e04ac2813706ae080431c847508fe15ac2858ce325c206546168da70a9235ca970ce231b0215246164ce39aba06545eb402387ce1a4c3808615024a1f4c3d9870919c616c4a4680230262561497040238d26185438087b3024a0f9c67185b1291a4d543368bb31902008c0589220a91b19b45d982ab016248840358131030e584a960cc830f11338e1f386930e02185409287d30f66338c3808709291a4b043368bb30e2e1c041558d4b2c2604d409883a106ad374e70d8dd306723592a46c66d17661c5c38087832b0a04c41ac8c811a96584a960d2c125c304d4098834b02da1e22960c5a52c254ace04b9220a35b2bbc714509d81c252326aecda70b9e36926a5c61f2b0d32063368c8099c71a4c38086150b661eca644c04f00d20b941884bf1a13a373c70583391ac12ede0708d4a87cf1a4c3808615024a1f4c336871707ce2fc44fac9f5176e0d625f8c66d17662fc2640c2ab2b9e0aa21f3c6930e02185433687b30bbe0f9c1558c812c2236f2640c3e71b5e1854349866d176604943e982a5055603f46408dc90bc632241cc8db7170e0ce430b8d58991337246d785e31b6e1c5c3808db506ae32161998b86990336bc01d8db70eb61c5c2ee87010f064b243c09585049246e46da835708b211fc6e18dbf066608bc6e0815f009a2eae1c98b8b170a216c282926e87cf185409287d30eb6177464082911b6632146de803d07ce37243c195ad048a36d41978d5d0c72) (q (ReplayFast.packedGroup 6 0x41a40c8819d20563abc877811f023a58fc05290ed02de0e3c234846521d6439c25d94a4871f05340248039055b018408481f9a4de204c09d416f81ba03bca5f84bf21d50296834814d00720184013802f1bf237ec3b88cdb21ce0294874816f016e01e42c9416f88b6129425f962301de43aa052cdf91bf61dc40a681090b2617f40b9880f21ba201419b812a80273e6408d85091fde02fc8558df91bf6109c815811f023a004cb1880a521da03063b88592814b040c87580dd029a012401c8061021211a4937880702560cbc19b94f721b9004e7cc80bf023614247f7877b1d5e43bc0a68049215600e4030810902e205bc87690dd066e04ac4038809105a217405281f916ea004c86580c121d220943ad838e8183117c06040a580c200bc052926f0c2a11a487394c121d50a8e151866105591dee0a690ab00c204240138021112e03ec8d5817102de219413590ed21ba0cdc0958803100e20344168b752196477c2ff94cf21d1109e2848fef029a01840138021032e3abc877889701f646ac05b84bf2cc605c40b7826b094a43ac87390ed21ba3b7419b9503100e20b443b81f90026109a284c021022e40ac0c8819720d23abc0b18896823701f422c847508fe120423d90e921d643b487381590282046c7f74141890243b423d90e708ea43a4207847f21d6116403e80270a92050443e964703eb135426b9658823700e403080271bf237ec08b902b032e3abca8580b71e5a129440540bf9f3200e40308027004237e46fd80bf1fde045c81581f50a1241a40b1811b0ef6065c75790ef112e03eca8580b7097e598c23a8f2d094a43ac87390e910170394b11477b82c600bc6fc8dfb2c12439c29e90ed0ef6157e2408592823737e46fd815902ae43b486e811b0abe597a284cf99017e0dc67f78117032240aa0fac0bf1fde11641b890e92a8e439c23290ed02ce15742c540bf805e07d4874954721ce02fc232846321da52d487540bf83ea43a4aa390e708ea3e640a6804900720184010802d017e202c03c80dd0fc61fc440687fb0a1241a444b810301ea3abc8758f2d2bee09ac102480b829a018400c802d237205cc86e85fd102a2174103832f071517f60b890690a1311d4084802f0aaa0d0e6e98f2d2c9e04ea05fc0bf21d908560ce8eaf2c7e04ea05fc1f521d2551c87384751f320534024813900720184084802d040e0cbc19195031006201c40687f724de03741a191e106b217bc2ff87032196048409d8215017e14221a1c01901ba46e4016820708ea00bc6fc8dfb02de0e84834863b01de03842fd90eb1e5a0d0c2738533089d01960a68039005a103c03280c18a9201240308109004e200c403887d101a49bc21d95a901ba1354060965883eb07d41b8c45b2ca107d67cc814d009200e403081f521da1204aa390e706e243742fe880b061e1d6c8fd480b8042006406e808502e241a407380ef01c23abc8758f2d09d6564c25f90ee8bfb103c240804900c2042401080190a8e04fc1a988130bde49bc06e80850b0e18ea1b8c4810092018408481732c62597c06e854726a50d4e09f834f902e10fa0fac02d005e59a4a67880f100a0534032c0652a0505060a6804900c2009c23f847b21d6439ca7d88731d5d0186016822306e23fbc0fa90dd045e08dc85590f10bfa11d4240847b21d243b487380611f320d3c032c32f040d01861b88fef03ea437411b90f10bfa11d4874848121da152423d90e7081e11fc875807d045e42ac11490cb00ca018408480271bf237ec1a98379027e4394409814111063cb421d84d501a917f60fa90dd046e43c411790ab0452432c1118df91bf6202c1a985fd0e9a18ea405c1f521ba08bc8558223005a202c1034e338a7a103ca678e3308552bc60b88896901707d41b8832306b21c0c39a812106de43ba2bfc02d04420ca4a97434f8a92019403095030a7a200c403880b10fa21dc45b857d0afe1d6c1a7477d804e46aa284caf11e590dbe2d285b483eb009c0108019005a00bc6fc8dfb0652142485582250462432c878836f03ea17fcb2d93230e361df441241f58a1242ac11290cb06de08c487883711fde01940308223021237e46fd90e903ea0e741cc877d0f0e47c48768f990a92516429e9651aa8e439a0fad0e90a1242ac11890f106e23fbc03280610446042401781f50902597c2a3813f102610c444190e7081e10fc2f7863a83eb43a40fa90ec869f0194111840f087610fc21385ef09f218ec23f90ea83eb04241b88fef00c2152409f880f10da201428490ab046243c41a7954721ce103cb33806500c2540c29e81f4aa8f00bcb04434f8a1242ac11290cb06de08c487883711fde01840178df91bf60cbcaa3834f2cd514261b88fef00c2042401796510eae0dbc3ac90cb045643c4b2f90ed2cb643a42a4813f101e2014284832f069659ae7cc95032cd3582487356678c2e3e62b2dc47508a559466fd8df92cb6599c01682232ca116e62d285b8accf43c411590cb06ce43941b88fef044600b408a8533023e3e6481581bb2cce43b41038399061d599e03083711fde042409d880f100a009c284832f2a06439c0c890692ccb43bcb31c1971d5e03ecb30c4c3016d596eb2d8508acbf05cc3c3965cacb737e46fd83531f3200bc197834307320e5c299811f2c1240ac873965b21da5976240858eacb7) (ReplayFast.packedGroup 6 0x46ac265428b8872183445740c1a3da475438d40658ace0522030d26f116a1602009c0131fde043c7cc8117205606441454013802601fc0418df91bf601942a38061029a05440a98f9921ba43b4060858e80c301942a38013010601fc030858b21d90d361948120814b047ca66406180ca151c024801301060184084802f0a9243a422780a51ba6139479690eb08d20d3481581111f3200e4937881306e204ea1a6c0650a9243a401780130106151c2278dd31e5a13540528109037238fc87b406580ca0a2e83493e7002505c614586748233103cb23406580920184084802f029e019481581111f3200e40b890eb01de04649a942ad902604fa0b8c065205604447cc802702e107d60f2820e82df534405b40658092053c08481ad2b7a0194409412b807a118c9374065802601ec0308027005e064c75790ef069a02dc87384bf007a43ac077811924dd004e0308109005e004c088810f20563fbc024806520d206b40a782ad21d605bc79680e1025643b421380ff1d5e00dc0fa90e9071e56f4409926f08b610b4873438f8a8e358a0fac2ad21d604ac0fa90ec825717f4032906902de3cb407082ad21d6004c0878fef029e044481581ad00920184084802f071e43a487792bb21ce00f423286150fc6204c3fe812a871f0194834816f1e5a0384009810f1fde053c088902b035a012403081092b52204c30a838f21cd17f6032906902de3cb407082ad21d6004c0878fef029e044481581ad00920184084847108fa11dc87490ed21ce56a430a881282df0ab4875816f0026019483481110a13064c8154427804200640b6847d01090e3e15690eb005e10b2156c06520d2004c0878fef022240ac0308109004e00bc08c80bf1d5e0ab401e90e7071e03cc1a6438f8026019483480ef021e3fbc0a78111205606b40848f2d071e43a471f81f8871f0ab401e90e7005e11bc21782ad007a439c084806100260444815810f1fde0194834802f023202fc1c78eae855b00bc009811900ca41a4077810f1fde053c088902b035a0124156434388e602120fcc08d2c05046622c8342817f00dc077814f035a01240fc406580260084017816900ca43ac08c9631112e3abc05f834388c6109a05fc1112056043c7f780f51e5a06e4045803701ba012408a811300c237e46fd80bf21d2580c3ff87f102a2054c86e90ed07ce20bc38d874b1ac502fe088902b021e3fbc0dc803700920184084802f017e43b40a987e30ffa2034095d0f7027a13542a3844e823301f49f2801281831dcc3bf91f080cb004c031c169266d004e0138f9900ca045c81585fd018243b4009853d2cca439a009c5fd0232019408b902b002643c406090ed08da018c7cc803900c20424013802d1bf237ec284819700fa3abc87794f52a1659842528f2d21ce011c93787ed100e21b41a1812a8bfb019408b84bba05659547cc4215894a10ca08cc0dd00ca008400c8119010a058c83480ef01c2039c8758f2d02df569c757411982320204013816f1d5e0374ad38f2d01c2076c834416f81ba037c79684eb01a904666fc8dfb023243aa052c21508e243ac07580e51d5e3cb427894b280cb3fbc024801321e20304876846d00c63e6401c806102120294874854900ca439c0b780dd26a5019606090ed002643c42368f9900ca42ac2f18e3282df00bc0b790eb085b11dca6090ee885312f405b416f804e05bc757834dacc243ba0b7c01321e20304876804908da018c0308109297653ea052cfef004e029403e847108de43ac873965302de03048768f990a7a012400990f108da018c01c8061005a49bc3f6880710da540c1a1c42d065e178c10390aa82df37e46fd811981d60394b1e8eae814b3fbc024801321e20304876846d00c63e6408c8547069a00e40308027005e06440ce817120563abc87790eb02de02942e787f282333fbc01783430232374c7968371ac9e0d360ee9068868700bc024801321e20304876846d00c63e6401c8061102649bc10ac44f09ca374c87580e51e5904667f780630231030600990f1042a43ac23581dd20d203bc06090e908e6018c7cc803900c200bc2aa844f09aa0d0c7f78117205613c479680472c9e4fd487b434381de43a401c8061021200bc02487e3101a0d0a10ac0c121d207d601794b48183009c7cc81dd20d203048758171833a3abc877814181fe20c2093c4eb01f2035208dc7770eda543208cc109027503067cc81dd20d20dc40268061002643c423080631f3200e407787e3101a042410a40bf88e605c42aa858a80c73e640a68fef022e40ac03181971d5d018e7cc814d1fde04640ab90dd02b243b40aa906900c6052c00990f1004e008401680fb112e11cc23c847d21d2439c875840f03ea595c05f887f10da10a42f190ab21de081c10294f5098e0d3414589f4817f10f41b690ca802702fc7cc8df91bf6004c08d81271d5e065c8158117023e04747f78141097643b40b880c089770504017853d084f10c48734127804e008407d80b7024e43b429e90e7071f130c877412789022bc208dc127007201840848027005e37e46fd9069032206748158eaf21de045c08f811d02de3fbc02481412c7e0294876877119b6439c08d90eb08c649bc40995bd0a8e0c3a08dc0ff097e52a443240a58a7a593426190e6802702fc8558f99004e046c2848fef0026))))) (q (q (q (ReplayFast.packedGroup 6 0x5c163a48602ae071c143868788a6ef1a143559376ae031aac32b56ff8ec614eca6756fd83221502b7dc60929ad5be602980550c0d5bde10788399072204ab7ac1e704415bce34c86130e7a17d2b78c40727655bbe309873d0ec9556e12d83252ab55bb612d94a4add71054b0456e982fe5a7ab73d1f1026958f6193963cadcb098c12f8032adc713ec41654238e66508ab70c53d213d5b7e34185e6911f223ca2e56dd8a5e1c6a8dbc723236d59f6391967cadb71afc24d8674adb31094a6756d78862132ab6ac17d2d395b4e40e81a6ada312a47de51b78e7e46dab67c0812d9b01fc31f436b86d604fab65c6770c3a1b1ab64c4fb0d8d235634e861d0cee109427d94cf11aa1b1ab63c19120655b162ce865112015b0e0cb8542ad8308341c4837e8c0b1ad43a78604ad7f15c42a056bd849e195ab5dc043007e0a8ab5cc02b005e0612b5bc491099d063e052818ead6b1bdc32b51c18d1a470296ec75525b95ace054868904f95ac603f807906115abe7d68ebd033a420ab56c24706115aae0ff82aaad53068c84144a38826128ab53d5e307015a9611e83a2ad47066480756a184b60c7c1f483cca7670fa49d9569f8a52122c2ce44c5896e131433a545f8812517ab4ec5292d315a6e0948fac9d6b40cc83c81931d6939e60cf81a11cf15a66244859cad2f586c05b4e6b833e0684735569584b655c2b49c99b01220aaab48c7f511a55a3e07e80baad1b196433384c8aca359441e6568b8e5619dc30e8529084a12242f395430b395a26a30830aad0f1874a1b56858d3e1b22b41c7490c093ff679e908303663ff28b1c40522c514262849068a45b00ac9165681a01a066c74945098a123abab3fc17b203959f639f85710ecd59ee8378f9b032240bab3cc055089600cab3bc23d044159d607f8772acaf478c16e82e50482595ab39cbb906b54e06334866d0ce64e02a27c757289d59c604f8091099d59be0528186acdb2ee48f5566b820a0c4a20dc41b0a7159a638c83bd0b5d481e3cc83cf0e3602940c19206accf0b7493f82e4accb00ac06a56638656569c1e7565f81aa0b6ab2cc4cb099e0114918565781ee0c4ab2ac32528c214bc0c185352142086401956538e761d0c65d5651ab4e33e2a95c091017133e618f8cf90222462ca50835899f30c7ca95820500fe090c67c53af84b24ebab27c21f2b520e1c1bf802f02ca0522b26c21f0eae535c1bf860907121d92a98c6b905ba54c4302564784c247bab1fd36501b602641e6563d84be08640f8563998fe02a458956338cfe1c942f45631843a07c2b11c495242d4f8e24493e3276d580e0bd925cabfb569ca7f55fb849618faafbc25104f54a2e35c94d7043e182494555f384b645c2ae6c2570d1e19d22cfc17f0f7a1eec327864d0de2167aad4c1df29ae11d422752458d1e126c92241c58d5203140e29212aae30c941e654a38d2a55c4a5182a8ab4f00a40168186924702a41ef8ea690870f8412882e922e609ec4218922a863545c9469430aa670c5c1e9953299931874664547d8bba51f2001c049000550163cc9404a8a31e64a2852858f324a12002c45f0009564e22d9622a5c308ac9704c8980da3222a16c5dd2859492e32d924aa92b1a44a4a53258f324c9220cc05508314f3e39393ce85c706e417155818f3258ca8cfc14f233d15fe921857e8bfb1cec2fe40bf821a02fa316c65b0c5954f6353953caaaf1684aab52bd8e564af2008c153002121de0288876900712fc40141f981ca07e2140c0e9050155460729602887b119c21e554782a656a23bfc49f0efd296e1128a5a920b05ac4824d4b807e352aa87c22f2a1d4dc639e9370aa5f11e42c752b981fa4ae2a94c4eb267510b624b842caa070584b1c4b75844a2dd2a7bc65b2b014c4e32d9312a99f19dca944c818cb63202a4fc399293d34ce3518d32a96f037ca5b4aed84822bb2a26c0e528993e360788f8ca82f19e4a0b490b8e82242a47ec14d11f923ee11d88fa91cf105447348dd848e2372a66d5cd108d530604795f2a97705a4a6354b581e657ea9c8c46f272147d623791f4a3c7010c8f154a5880e45c2578c32315e151660ce8f9ca78b0bfca0f537f82fa166a99bc0c50d56100c909892d108a2254160865509bd49de0ef821f24ed230612388c0a57309041488312827f05ac09f445588d203c43f143e781fe02ea156c47109ca115209fc3e72c5900462a4810d027d00160268549000700440028003055947b6041807d0621478602481530fe107ee11585e303ca07ea87bc6b1062143c60299550a1d703e4275934ca1d31afc27a50e78d1e1b92865c131026e009cb188201235540ae07e87729fdf03dc9bd4edd81fe12fca5f450b835e142a213c16d084e04c271fc6590cd20a92719c413085d37ee8f3830e9133092444c4cdb813e027433a442981fe10a2578c321006527d627580f90a3522d63588491115f1a3433a487f830200ca43bc163257121ce3cc93c490db0b1c418c0f7013520b624384aa901711c422842e3abfa043471f42db85c619a416d480992621ef2403c5af0a5e1732402c403018a3b6a401c7970982024493e961a86e30dc426447ed923e23642f641c5838a208c497477f805600bc29a81850b5d1dee38283808ee702448d547718e8a15c49bf45fd8e3e4e52216c0b1071f097405043718d2a) (q (ReplayFast.packedGroup 6 0x275c4e9873b0f6a1e4c3918b01175a2e14094827f03ee2ffc24a85b1154650f4a968c0f100e060c0c095d3077248840558b3526ca2012a96c6b10a1e5c7c8aa84c8a87b16c45808683064a458ca968b35083e5bfc97e85ec975b1cec3da828b0e461d6c39a83eb2d8649c48b18c2d0b622cd4293857117fe5bfc212972491b71a44bb44851862e094c0fb83b110a20cf23facc4d05161a2c39d878d0bb21e4c391976f004650f45c2812907aa0c5ca568b350d665d8c17f8bff175a109446d87f50f5e1ea46168fb72f1f1d64b73543d85165dbc011873b0e461cd4a6983ef0b6250f45ff892b11b6191459a576f8e765dbabc6c6ad0eae3882bc5c2092f1307dc1ef8f8aaf0f509c14554ad87fe1aa412a94acaedf2c0455193a588024e948be57578a5e522ab7fc6a90f6d4ad666d81848feb1c8c29385710fea4ad2a1ec8d711460a2c391831d2ede30b429385712879509e62687cf18a50cc630e86770e761c8c496892b284e236446b85e906621d92b79c51f0b315bbe354922eadd3240445e8596a84f18742ec873b0f1a1c8c496892b11b2235cb7f89008df702f417246438f221af43a9828b0f9e313439185c30b7e303c61d848b2dd214a434e89d713a622fc44a86430e7a312c10f81df24ee10dc22584df297202f413182e48c8722fc474923d117a274cb778315064e0ca437d94270c86312c0ef975725155bbe45e88d7117e2384b268c4b2de65b04b775347884a49ec9a393ceaf0b1aac24388ecae03101c5e3483f89165c02328c52902521c8c18b817d07aa0cec2ce86550ca220fc1d857838cd20aa2a8ec90f236d51de34782a6a8531a1c2fe53f7923a228c2a0428b85161d6c3ec533d8d4e1eda485c60d12151d7e34782a88ca70f24ae98fac8c8b0ffca3b428b98a21d4c32286530b8216fc616875f181e149c2b886af0516312c710891d27f251bc5c296f116010a2e351828b1891194e3298645080e0c943a98723187630b429493570ae21cfc45589090a9a1d9c09c94288ca719142e18c3b181e194c97996f1247a2e1449093f88ca71c8c61d8c0f16021a1c99f46458e4619141fd840b178e31445518b3507ba05e412a933d0f411916628865327ee19142df93f68ca74fdc2df8653178d33c630e8cf08ebf1d6c3ef46538ea61c8c61683dd0a4e1cfca8e87a086770c5c39188bd118648f445188532526150419d83b10ebe194c37d553f87ba1e829fbc723178e314461d817d07ba4d0ca094e218e7e15c429388ad11ae152c9cc91b68c8b1d6c1878723178e31446168b851546149c2b8873f07ae0c5c710953f166a0ff432294309c432f1c5c2831718a20f5c3c88b0107e638841ed93589c4338849fb5781a402504a3b8c723189a30b46258771181d5dfe33b8656aefb0ff4a18541781ea03525cbd4170f392e565cb8b94aa7f1f7c1fa953ea9730c9ca5c577b80461a4c3cb82572db61acc17f82a505520d7cafc5725ae4a24aaa1ec541287a59f2a9fc68f0816095c17f92a50b8252cc1544badaa7e10d423b86e4972f2eb427d8b96aef302e4a9580950b5d5dde3a8871aaa3b547448e5775864a496ca3687532ab15b0e192976f0bc219b4b6183ccaee706447d55771977215aabb7c7970a5e1d64b5e576d808601041ae56bd8e6a532aa6ac5bb224950462d994d2a4e349c43d9532f911a23642ec86812d7a4cba917d22f2361236e34084250d161e4c35982ff2836095c24294d5055207cc05188db282150ce0bf94330b315dae91e91b0a8bb1094a2e57698b621ecaa01c901246e500abb3c6b10a1e1b929ded3bd11e15b9693e96e50b5d5c7e287971f2d6d5d9611c8220aebb1aa4bae57638f2e1acc8e14f938f5e3e4abb0c6ad19b55d7e28f9412aebb1a9c5a740ab8d66498a044c08901be02aaae6c6b32b995d6e23c8592aeb308ec184575784c659e2baac7950d7a498aba9c18303024882ba8c5c12b515d3e3ca86bd23854cfe99f92f2875f05e41d7571bae360f3aba6c3bf0ce9547646b88ad0ae25472b72c5350a6e5b9433a551daa3a59f2b5bc68d0a1e5adaa8ec3892a3a1532ba5cf43200206cc84557498a1e5d1e24884ccae8b04e4ba255f387da57caba2c38923d54d269a492f2ae874d4409e573b8e6a0facb9d572f87d65cbaba0c357027e0d720c7ccdb031d5cfe0d18e7eae7b336cb37573b880e51b49d9957319f15ce619284072e6f0fb49e45735a692504ab99d4d32ca31cd41f5831f0f661984b28519589fe465497956cd8abe1204b6657318d6a180a46fc73f11be46daa0dc6930046506a890d1210f5e450ab97c4092c8d4af629492bca6e757849b9572d80d200cab95c3892cf95afe29396beae53098435982ff262a4b9c3cb840528c20b740c181810432488491a95ccae4f12542675725914614fab91c1470a660482a13c5db284d5c863ac9324ae3f530427a56c38e0233e2b4ed61b0171517648b925f2d3a14a448e88a3123e2234b61945cae3b48049db406188da0182b8dc25b07f15ad6b5a83b0ae331adc301571795e21c6ab8ac6092e2154c65dc951a8437086ca985713a3c60d6ab88c74d0e660e643c443cb879e0f2cb87c31f07f15c3613083cf07960cac19696690cce128424f966700a600caa8fc7032a3d5c26b84908aae17065c74f5559830216acaac57098772420ab83c4251059) (ReplayFast.packedGroup 6 0x316e39a8c5a974f1cec5d3828a9997332c669860d199d33266648cccaf5f3094610861d184d229627c8487114921d643a862aaf5b0a2caa1c501232d4ff68d8954328cd4ea639385770e764ea29c4c47308a54cd63a58788a4bb1ca499a48cf919e49749fe87bd247a1b9c3209388af5713e48c457a98e9a1e22bd3c4ff0cf2174448c879caf4b1f949db57a38e761eda950d2f3025214a495057a18b6a1322a74c7bd26ae24a2958c6e50d161f6241bc22525612046408883729d15e7e14a902aaaf30a3cabc50f781ee20c487b80d8af3b11e4022804f01ee2302bcdc0fd0625223e93d8425111d5e66248850f09915e5e05c952b04ce0f32bcac02700f204ca4cdc25b00460fb43458799244e266c15597938da2586a9e8c26127a15e4629592beaf1756fcabb5787ac6635d49db554f899e40acaa7557f82fa55fa149c6b304ae0bfc14982a8aedf122432b576987ae2e42bafd37925f5167e200859e81571e64055553f8e4e54fab5ec7932d795d462df9750a3871e5c8e156a9833a5aa2b31c2652cc55b6e3cb96daa3831e5c8e055198e865462a33c72b28cd5d263469748a8371e4ca0d527b8e5649eab18c3272c6150de3419436aa0b012ca82522b8f3248aa9f8c15b27e1561e01d9586aebb01ec31f482d8d0220b2b98c74f2e61153e02680490a9d5c66b8c93b6905b1094416573b923e2234416573980f2146aa93c60d091e549c94f57198c1a5c62416c4f910595cce33b95458c3a554caa29724ae5723242e857258d3a13fc3635719a6f24a7ab80cb8b16460ba457556ff84aa0eaab65c69d09fe5b2ab79c2ff0dc95b1635884f4ad8713fc36556bf8a0219ec365484990920bc2b5ac7970bba1ae48e1554f8dca1324304954ea8171ac4a05569f8f221aa412a8656ad33073428085d4ad0f422c0d08ec0aaa71c84aa94c7589fe140463a4b938a022e4aa01c793280554563539514a6bb4d7490948bb8d7e50722cfc8bb22d6167ab3cc2570d660bfc16e519181521a248c8563f84ae0fc2ad4c17d2d3154b60be96c4aa3b0e941f855198d4e484a5a9c6a916a553d67599073032640c2a37c25705bd4eb69d68868852758ec16f428385060a4c33a4b538d4e2d4a935c19f24d550f612d8308a84f16ccb99540f892254b2a01c6bf28352b4e0be8ad2a77b199c16f53b98d5a3882303d6790c0d4e9e0bd975f0f6d4e66a37935f82f65e02935c7232d7d46d632c91b4a43f19e43ce51b5962a134423b8520865b0cb40c083c8a31b011401f84d0a1e700b40c2486b890e1b1c9cc84d88437097c10d43b390d60eca478d3b912111dc612a97848ed3126cae64643aba604d419683c8891f1c8c9af43318c2617ca145c73b11dd062e3b8818b0a522f1c14583fb080a5c0459a8aa318a61aa40bd873b21e50a2e3b885290e460cc4616857105162e140948541113e497ca09817b15450a2e1988c2d03162f1c192877105160facb2383c9166a05dcb9d8c530d521086478851f243d0cc60c58bc7051657cc580832513ae274c3b885290eb20ea45c2812907be108439d8c490d0607dc13f8bff091e190c9798c0f0ed2313434d83308ed3124434895f3064a54b43d89721274e1662321c723117e22f446c88a310a617a42a08761067d123e1e495732ba65e2a210c28b13a6275c0c58bc70eb20ea45c295f316021dc462994270b8619f460792f3117e2364b438c4887531cd41f5940e86771a6c90f431b99b6063218cc78f0f6e24aca0189288317062c3b885290f1e2e140be812907aa0cec2cc418b8c861dc4616817d0e7e062c1fd87c9277a314a0c5c643185a1cfc2b8877102fa27544e8831d0a521e3c1458723189217643b48c5311e222fc45e88c3114622b446b89012526150429f926b06360c640918421027246d41e883ef0316463445d8b0107522cd46a08683289e203c62587e10d42123c32b51b58e6a5cac1ac47698ee20a2c39a831d0a521c8c3e78c4d0cee1874a0988bf117a236445188d70bd215043b481f302460e241ad48dfa0961ebc81c46438ee2190c629852911bd43ceb7992128c871f243b88c490a52190c62988dfa8662a8a321c77102fa17643c7828b0f9e170c6268c0f0cee5a7c34e848b117e195c12a8b350c862a8a3fac3d904a619f4b5a47718fea31248798771185a1a6c39d861d2a3246da3b8c28b18761dc446f90f30fea312430e867718a62f1c5c28c2d2e722c04a1b88d92a39237e39a89d313ae314c5e383eb2ee9201639188048ee31dc43c890f30fea312430e85d90e462e146168317100b149c46f477185161e448798c4918761fd46298c2d0ee2102c59a82550d3e187433b85d9236e243c46c88e90cae5b64a6786c7090a2ffc20f84f70d2250f23b8d0f318761fd436085c10ee20a2c39a831d21e630ec8da85350b42534c402433186621eda879c7f521e61ed4360875b0fb950f62d884c8a65f478c1c150f3987616fc6294ee38eae5c625d6c09129e9201661685710eb60c3c5808c3b0fea1b042e087712b522cd41858aa305d20ff487947f598925e1c61d87f50e761e341458c4d178e1a2c4028023248a0fb4b948c0f166a5d745519435125a2eb45ff8487265d2eb61458023248a303c5519729166a03141f6832504b60f34b1f85b12c46534c3568b852ba61b3462581290c1a3b8a402c28b0d16))) (q (ReplayFast.packedGroup 6 0x122c8d08821246e45a42cec59d0df24892468c73f08721a8c4684b658e6a30a45b28c430b7e02ac38e96f1153a307c60d8afb039a15cc9e093fe924b2494b504b5596aa170c5a653fd961e170c5864b6596ca309439a8c1d18da16d40e88c1f276e24843f4891724be247c46c8c430d5e19fc38e8701153a07740bd81cd203a166c9f185d5090a2fe427b92170d1a553a5b2c6c116c91e96355848b0f4948fe39f923ea5bb1a7496e46a588ea11422f9c73d0d4a17ca8fec5d923f94f1634793c48ee31e443b841a5903a06929e7c73d2e314f0e0f48268a66f4cdc93d4925924a4eca9afc673099148769e1929ca1ab03dc165975895671cd45598c06956b187434f82e924392ace86a8c0903a22fe45598595156a4d7c9db53a98c1210dcb984ab397f202ac0e886fd17fa1ad49db891d1c4216fc9d48ab2a78724649db4ab583a219fc055871d0dfa1ad49db891d1c422acc55a85c3267e2ac29d4c18b246a4edc8adc9210fd2456a9d1c3d125f54e762b888a7884a4e1445393ce91a31834468533dadb24cde6ba9384a5bb1874b6452bd82764a9ea718814a51f497c9ce451fa5e6147c99e52858f6e1aa4597524fa7de31ca91ac577031547f634191fca407316c9404c9f8d5a4b74301820d193d2d7634d86a916b943563da8c438e66310a65dc73b05165264aa94c9f886e4cda636c73518512d8ea6b8b6281571ccc0558c438e6a1f62602d20f0f792f8633f9510962f15bca404b13a1de3cf415b90d4914b02a476245838f7a1eec327858281571ccc5558733189e2c5c61388a501560f740e685bf278630d2452cb1318d902ae5898733188602ac2e08c1481571ccc5898c430b7e2d943578be116261ccc6218c27189e07441878c350ade02ac4528c04815713545558c4f0e021a3424a91c1015607749da8b3d039a031478d4be18e662f3a589cb130e662c5c0e8867f0e3a480a41fc255107d2c4e3998aab0e662c4c2e18c1496272c5c5898c9f27322f8264fc529162e493c0e84be196261ccc5838bcf16ca074439987010dfe096c6278c15186a22d42b792bd18092c4e3998b1716ca1abc0e8871d0e0232ec64f852b246a2c4c9278be1248e4d0463f524f82fe5c742cc52358e66309c9cc8b16a4074cfc6135189a6b64bca888c8a1119112c629384b09a6724b4a1745438a5210942a14cefa22242ea258c56f0a7d12ae24485290d0210943c685d927fa46c495e88bf117a23644468657114649ec25884ab0d42150c118846b01d6056443a4ccf8c162b8a636c7331885316ebd28928987b19dc2128489236214049014c018e824e6a5f2c69b0f792e5e48c946896cb1ccc39a87de9693182c6994b2789fe544448c9188962f1ccc39a8c6c95d35e04a8849dda4f635d43cf49858a5219fc99c485f8d8e107c27b97a083a31ccc0e88c588beb247446b891f11c21cf438e87050dfa17d4b60876483a3074461046278d6647020e8cc5b13ba1cec0e886792a22245c8a988ee83a3189c4ee873b18b6062c9cd81d10e3a1c0442f86ad130a4e149ff8b1716ca2d245749623164d2c5e62d89dd130a1c749ff93850e764e6c3808cce930b1c744ee873b031615dc48e88d70ece4a7c451854512421fa4313832f162e261411b85770ba211ac6694b1793ba1cec0c5891d11ae4a7c30494d703a1217e39d939b16d633bc42f891d11ae5bec94f485fa70a2e5cb5a8c908c4f2774354818b0aee316c39d81d10bde0cbc38e93a90f6e4e8c49589290ba2235c3f2929f0ece544411b846b02b619e4313838b118a217a4eec18b18022c5c62d81d118ba2f944ee8c3d0d6a1bf42df8acf1c422474a9f4beb8cf254424eecc5b03a2317458b8c0117ca15dc8ad89dd11912f962bb86b50dfa2fac2df8be5152e3884465915a9ee713342dd4c018a5215dc62d871d2ace300448e89171146304692f85410322504a600cc5b0aee559c294871d28563dcc45e88a3033e150258bc577162e231c6004b17a4be15dc62d8c5d0e3a304491a928f0ba623243f293ff162d48d62bb8c5b0e3a30f42948f732826333648e88a32df930462bb81d118ba1ad437e85bf182238846174c1191963006aae85d2924b0f0c942969303fe48d20e8c1d10315186eaa589168c331aa412a83ff07ba2494a9f41d18c3231740e88c5b18aa1a9439e861b17920ffc909892913bb1f94a9f461b83a2315430d84031549186e39e8c5b27361c742bb8ccd0e6a1c049278c57187a4a9c9228c112aba54522a2c039007a151230cc18b18b6300462a953f0e7a27644ee8577065e1c7448e892111ae1fa494f87670c361864669c5d30ba2056c0779520980315dc62d871d2aba334c2bb8c5b0e6a1c045e48c570d5e4a3c2e98c3d11921f949c295111802588c953555d839a2a92669cccd18a92c5eb788b1683a307440c54b378d1a02aa0e8c1d1166d2c9ea9f8b2683a3074462a8c5d0e3a316c2bb8ccd0e7a1c049cd928112521f949c293ff199f2c0c62b8c3d2ec630020e8cc5503a22cda454c559061d074635e8c5b0e6a1c7438081d112121f949ab93850f3a30f460091c3254d07464ec89dd08161cf42bb8c5b065e1c7438286fd253e1d9c30c861b07120e0409c88a902b60e2c42d926f03a22a92454d28f115230f42df8c2e999b1cf433c86132ab9153638e86fd115a235c2a697450ecd) (q (ReplayFast.packedGroup 6 0x2ccc1748afe99635c6c1e44a2d831628b264ec3df1345326e84587af20f93266a5c918498fb18c4319808498e71d2c2c94c6d80de01ac2c54c438d620154027849124e530de35397a2982306cc84b84d721352f6e26b8ef697ab18bcb824b658e7a549a5abc7312aa92d56a819354914b109445249c7880250d48b59224838b100c0e249c39386271c0424b4d816e02ec347961a868701541a14b458ce619848c64b0d892212f420884f495931a4c3d94ab987b202a49d68ab587b24f4a37dc20d0df52ace192821f28c2513c93b837f02ca512a549d11d1f5a14f48924a8d833a3ada541c72926811e9623884528e8b1d143d2488b81561e5c33584a12e2d218610e88e28def0f540be93d48deb1764bbf43b190c20ec2374c6f50dd21bbc37b888a896703fc8dd44ad8966191c25649258bba18ea376d119124a1bb4a554925a4261b9c88c48d18cf21e7a433c2450409217e1958265079d20feb0d80b490433ce483e81b31ff11e96351920c8ee31d0c9ca433d8e5e04a419e4735826a574ca424733812200ca2a2c3e90a8918963cb96dc8beb1b043ee45718156010c020835a8a9b02acba0454581560c7cbb6892489fb125429c41d18f5e446a055c0ab09fa17d40e8871d065e15342a2818a8a9b1cd497f85f5015613f40c585710a4e1cfc62187c90a9a3392311c4d50b8d153e0e694688a8b149c39f85710cfe2f8448f891d1242236445188ad11ae1fa431185450a9e46dcb3e862519a51bfe30e860d18bd1a7e02588368beb02ac27e818b0e6a17d434f87330dfe30da399c6ff18861cd42df8c448dff02ac27e857703a2456c5f0469f98861a7c2fa8aa08d3f16fc54f46238846188c2f345f589fa310c05581d10e6a1c7434f93b70bea247234fc69f182e170c61b469f8aee4bfc9a445f58aee14a445193b72ace304448b44fd983e13f40e88c6d0cfe1e2c5b28c430156176438e93b7123e1a7c54986ff15821ccc3b88ac90b862ae441f86a31506102c2fa477198da13f40e880ab0d3e1c7462186ff15821dc42e18ab88ee32d9463684fd03a202ac9db869f123a235c38e8a931886247c33f878b0bb21c1499c883f0de22a0c205964c8e674edc48f867f0f161764304860d159250ec55c883f29ae2a0a37fd3b7123a22b433f955f151a182430684372e622b2234fcc6d03a213f49db891724be2d946218bc102fe4a242cc848b0a56306c2cec5c3181513f638e8c6d0b3a2ad460e869f1816245c2ce84fd18da074433f85d90dfe2cbc3b88bf88dff16740558c6d183e1a7c62181d10e3a1c1437e840b0b7e593c37f8c7718fa15cc46846ff8dfe4e3a2ceca9d183a16743e48c428b3b16746128c430b7e02ac60f86ff188616fc60d870118861abc8e087330dfa16fc055869f03a21c74382964f181623446114733988616fc60f869f01564ed460d857309fa1e943998c430b7e0c3c34f8f41165e031460547a587fa2cba37fc57318351a7e4108c1c8b3b167460f8c6d0156074430e867f16ca310c38e955f276e2f6c48f85c311d25c945ea459d983e167463680ab03a2187433f8c430e661c7438086ff0d3e557c9db891f123a245c47488d724be4664b92885f0b862b040bf928927c6166432a8c770de217cca8487a490bf31b40558c1f03a2187433f869f276e247c4749725122e466492f891d11ae310c2ce86bd0e661c0437f8ab902fe4a249f185990caa121463986f10be6539c3d2d55307b64ff234fc7a5183e31b405581d10c3a19fc621871d15861a7c1ed92fb123e247447488d72e4a48fc55c85c315811e9660f8c6d03a21e9442f869f193613fc90e469f90be307c621859d0d7a31b405581d10c3a19fc380869f23862c34433921b2e491a7e42f8ab3183e310c63680ab03a2187433f871d156a247c47497250d3d2ad69a28bf89567307c2ce8c6d0156074430e8c430e3a1c0439f8573247e5ccc4848b0d19361f94ba7924e90bf307c63680ab03a2187438e885f247e5e94484485f9886170c4108cb08f4b307c63680ab03a2187433f8c430e3a0f6c97d891f123a23a446b9725247e1a7c2e185c119611a7e64d85bf193117ce0bf94190df216622cecc6d0156074433f878b16ca176439a871d0b3a1e942f98cbd17be32745ac82550d3e217c63c93b70912490242fc4910d3e187433f93b7156a247c58888d911d21a5442f94ce8be71c740e880ab16ca31b42ce87a50c3a19fc62185f317aa557c2e18bda8be71c740e880ab16ca31b42ce87a50c3a19fc5a693b7123e247448b88d911c223a446b925f299e48fc5ab86c70a022d145598c7d2b8a17ca5a6cb550e3a1cd40e880ab16ca31b42ce87a50c3a19fc3c585d90d2a16d49db891f122e2364474925f299e107c5ab86c709ee132424284910cae09545a64b5598da07449db871d03a202ac5b28c6d0b3a1e9430e8c43123a235c91f8b55156a2bea5abc64d0d3e2d5c9448a828f4b187433f87a52e4a5e9447a47a58cfe176465e8bdf0f4a2d622cecc6d0156074430e867f09fa1674433891f11d25c9460f486798da07441ee92fa90431704621459d9886170460544fd96ca2f02160d28d25f50afe2ec877111e64b720e7c3fd02fe122c41081cf10ce22fc2ce41cf839e0314355848b07fa09543c885d9108a225441f91fd057e0b049f58677044e13f4ae1482182fe) (ReplayFast.packedGroup 6 0xbbc331866b0cb617842b687810dca5204576816710ea566c2c284cd268d09e617784232a4a09e2211c7090e021b743c4427985de075413c875b243211e470c815b0dc6382450089fd046603b4211447983e61784ad686e110ce3174638963310f624749d1847d0e2e1c041ac816d14210e3611980ed05f109e63ad804324321b042f08dc91b6a56b4370863310ce0cbc6d9826b04660e3430782af248652c20eac2ef0e121c043048c7104f24b643ad878918ba11e4371886303aa11f417786c10e121c5c2ee85e118ca18442f6820523c601ec2ae45ed808648642ee85e104d617b419782010c1e52c411082af2a4a0e366da8db3071a4b1c179460f88fa059c43b80851b6a36cc06e93e1071917b623e87090e2e1784103835f2626157603f83830aba0784ac441d58e121824380878908fa0bbc37186c10e2e17742f081d5040e08241af822304d60e0c2ae8c65140227f43078dcb02b6570c6f141d583e61c2430487010f1211f417786e30e4a19fc3ad8717144a0d641e892fb123e23642f6803d08ce07526f1cdff0be2378a6e5cde50be2383a0eac7170e020d642ee8c6518a618446e58a0105de1b0413581d503a64b2cae18df69b97010c38487170bc208148f1807f0706298cac797230b15298e3848717070648642f085df2436045c0194a2588fa4864384871702da0d4450891e307061564a814a11808619b432d82a9040203fc04249a58cda196c1528b9112f3464c585486390c61c2430482790e024b643c4952508f1218e17787090e02182413c92d908f21b8c62e87890eb61774acd95952b1651a411b815b10c603b46328a012449218e6e685e31bf912f625e842e88f3317496c82ef0e121c0430482790f121d6c90c86630cb61b94a40816708f2157443a959b10c521d62f0804304824ab410248638cc6196c30482ef0dca4864360866b0e2e17742f088750476088417f8303269202148748571134a218c5318979144a07dc50884f91bb121d6ac5860919b247cc43a455d8bba177c2ae845288f31c2430482790e024b643c486630cb60bbc372948102ce31743ad8c710d8217742f0807d010611642c2847908e64ff447d81e11b9621d4ac54dcba9021c5c38095cf2672540c1ac4875846e5654a34815b1b96012c6f48dd91baa03bc2f888749bd3178c0f28e371c6a03bc9704dcb9b96178c6f453fd8cc6196c30482ef0dca1c2433587170bba17841bf820d04424d2487485dd276e247c4708c6518721d1460c52e38e121c5c17f8305052a490c5d0837ea2eb488432d85df2a4602b48ba42798bba317413c88f8a3270f84971427998ba182432d82ef0cc609e43728c710cda320c1cc87851722464c97d917307a20a94585519385de280c4ff8c5307322e44641867f071219b432d891f111a0cfc5859313054e4c2405185110a2a30648c98c08867f2474429891f11b21c9433f83e103ee376c2f6833f0a7a30aa13cc27925b331742ee88f998ca18346374279940627fc62e824705de31c46418399073a23e413c82ff248601f41cc8b9116824b649fe8bd2a5b30bbc62985dd18ca4b640e68aaea7fb19fcbbe8aaea5b31e141ce8c830e1219b438b91a727fa36c41c383cf0be2045c0a485671b7d09e6173838918ba1c945c88b0b07c207dc8b9827923e636ba13cc91d10a6247c42081f704f2067419f48f985de1b8c123930911f20c0c18380fd248631742ee8c650f0a0bbc1ce8399190631c4336871725b252141e6917127fa4734b055485a59a388c70f8db70b9e314aa40c7090e2e17742f0838111f652c2a34d5c71b5d50665eb8db6974319b432d8ba1054d4ff62ee85df1b5e36c42f185f11b7a36fc23791f500b210ba9f5c3d1033e33a4b1a8d70a75b10141f842ef85de31ac3ed87dd00460e64641878318ba4eb45859395a72a2e429eacd5f0a7a37f2670cce11cad4e560fb8de0a68f31746388c2b187230243929346a4ef08fc92142efa7aa177493b86350f024e543ad860918d61c5c2f087010fb6008c3d7886706ae31746328a0113fa2c2c5c886770d3207dca1b8dcf1b9a376c43d815f05de08cc47b91fb08d21b1a9f1c5dd00fa01ec31c53d5a4ee17843ed802310ce1774ac2860918d619ac32d8c5d18ca314c33b869927aa4f8c43d88f70d8e13dc28084c918114f8e61580231616317432d87010cd61c5ca1b927b172230241ad84c909a204c407f877ca7ab49dc9e9c5df2c114f062ee85df0d494e562ee927704924b2403e9395062549de3ee8c6b0e121c043ad878924ee4eb62ee8c5d0c16319293bd3ad1aa649dc0ee8dc8a76b2d041748b0aa4ef011c70c92771bc208bc01d80e102b6108e2118c5ca75b386493b8de1045e00ec9ca93ad1c1259146e4815b01da31745008423985647ec22c84232b4638f29d6d3490615486e38b870906fe0ee404b921b08194e5601187daa6931c2438b82cd05960dfa99cc5e1051e4ace1208204a4ef1f7438487170bc21c043c487db004608148f1927707054a36aef8e56906737244198db2a4ef01fc041960ea4e753dc8d3524f9bba178c71d5241899e10ca912c60f23f5391e6ea8e470bc638d290ec1172565486e331866d042e0b7a906d62b23fb11f42904cd7977604a466b51a18d664c5a8c6c73b0a3d461623e8592a233062c6274ce58a521664900942a99a7)))) (q (q (ReplayFast.packedGroup 6 0x351625f85ba95c711f44174abfa8d235940d681b31b4249cc6a24abba3e616fc2ee94691aca540c6c187c91c5607746de81b5154e47cc2df85c10f9238aca348d652a06360c0ee8dbd036a2a7c2ee85df08ae38d455f94691aca540c6c18549087238e455d816d0b2218342408e3c957f2b8c5688439157d47ce8f994f693db17744f65553821e4882aa7d1ab0999549e3ec91f39c7647cc9ea54f78b6a38eaa71c32f0fcd47ce01194691aca538c68e91f329ee3682a8ac4bf07cd538e0d094e2a9ef0654a71c7af1c3552aeadf91aaa933018c6de5273809e49ca3d2c5dd0bbe1e92a47cbb91b0552162be92350b0151a60ee95e91b7a38ec0cf8e1b27fb16943d785b48e6717842ef803f0e654fae11d82cb24854f560ee8dbca76b0b349bd53a3848e041437183128fe31fc43ff80c6a72b1c5c380933906b2573a9c3c29506154de604780b4a68f092436f8638a62703840768d3ca5c7276ca1b895ea5c31834aeb52ada55a06b40d78d2ca5b3013c02982e49c6338c46dd52bb81ea4f92956cd77037234d2939c0410bc2177c04b8111006548960ce8d0ea437382c6da819f2bd6463c6b051f3a31e01a43b94e558e4a4d026f4d3b518d5363e6c78dbe9137226c236846b1c91226e44d8e549bcb177c95d4d8f9b6217c46e447ed8cfe1c943f693b697db17742ef84530b7a11425d0cddb0a7a356a531c2472cd528960d08d2892f30d2430b42efa8d2372213cd3d51c0507560ea82ef0fa609e247cd62f235523c65128787833a064c6ab460f8492249223dc5e1256509e62ee8c5d18de23e413c878710c6075401185e118de177462e88f904f21e1c4338b0b11e2314c4bc847b172207dc6ec8ddb0b9e07746d7447b91e225e40ea827918a6008c2f08c6f0bba317447c878710ce1c84585868318ca280c38b87010c1e18ec040847b03c6298c3d7835706ba0e249b8890f11b217a45778bd719c609c413b918f1a252bbe6d982711b6d298e335865b099256bc05d8a008c1f075462980230bc2219c4ff87170e0201fc125823f03c60d5c3d78a6307d656bc5e9860f155d25e613c8c6f0bba317447c95b70f0d23c663785dd18ba23e413c87870dba0bba3c3c5dd18ca1cf462e872103aa008c58586831c121e1c2b68763121e23642f4827111e11e1e19f8e5484f3177462e88f904f21e1c08081051b9225e4b008c528f0f09e42ee8c5d11f21e1c4bcc1d52ad237249f588f19cae1ebc714478784f2177462e88f905de1b8c62996011b92140e0f191a702c6520219fd235185509e62ee850283ab177413c838918ba31c4632867f0e4a0cfc1e881d518de2e843cf41d583aa1e0c13c433f93fe31c45018c5d03aa09e417788f119060e641ce8c7d17220cfc1838978867f09e44788399172207543c38c8318e231741c4866d0cb60a94585833f22e523c66388c5d0e4a19fc2ee8c6504f20e2463788f126e107566388aef04f2075462e8b0b17da2d6c9ca4bed8bba319462e8aef1b1e09e41c487170bc21c041cc839518de08141ae937107a25d7a577c1d51b1e1c0462e8de515de0fa48c581f32f0d2bbe177827903aa363c6b886630cb62d6c5c8927315de372472b8e29033a06446948dad17da3b743724de59b1e09e41c481d50e2e17743808c5d18ca37941cc8c6f26e2243c48488d90fca58cc97d81f307a20d726f2cbd303aa5da41fa8e289b1f09e46f281d506922d6c6f08c5d172207dc585961d1b5a2abc93987e71b9206b46c74de583aa19b438b8e291bca37a4ae883cd22eb31c4bb48bd29bd3075413c8b5b1bc238a4336865b1bd137960ea8e2904f219b432d834b18e237846f28de99a520aac13b8b0a9bcb280c3368717231e0f341ee8bd29bc701f428a80b697db03f414a979f07e65184b564ba1a6f24dc2500cd0d1b6609cc6d749a58bc2177c038972c90eb08141a382a884f32abc6f194b10e2e1c241c082790e022fb41ad81dd10ea269490c81d505de28041fb8bd3081a2e840bc82d9231e35ce6b98d31036636426f1c2790e2e1c04b398bec9b9708fc1104d799b2a36641398d0a97db09e40ee8875134a07545c883f5155e28043f3958d039a314a500c7090e2e17742f0838129620ee42028221047e37246c781ad1b59277643d891d22e5269638b870106ae31744d28c7090eb09e4a4088750e021c5c1ab87e717e22e4243ad48104f2075417783d110ea0a5450083e90fce27745c84a25a5e235624eecbed0dc219ac32d8c5d18e219fc3929387123e23642f3841f099a30244ee8c2a942312044924a0185de21d413c92e290ef08ec9214875a90209e438b87012ce60fe2431c07d00f624922f6ce051bba09cc692455d9bee373c1398d1488f308bc1198dcc84f31f6402182ef0e12178438084790f1256b431988670dbe09e42f692190e121c5433687170cb61c041ac924b055205840968169291e4884058808f18e22f4c55785bb07ba3ff213cc2ef0e121c0423c87890dbe178443386330c6209e402192190cd61c5433687170cb6177463e855d070252c411082d910c6492c15480b3112e16ec2d78c53155e311cad7967e90c70a6c0ee81068abb1c2438084790f120bbc90c86df0bc2219c31895ad0aba17b61a881d50bd9183e0bc8d908bdb1c5c3808c5d1af231c22aec0430e2e1c041ac810f22e911e613c921903aa) (q (ReplayFast.packedGroup 6 0x75c2ef82150866075c0458de50006173c261819d1a41085600180830b9e34540eb808b1bca177caf6961102d636f40c98d208107075c2ef821503ae022c6f280031aca022c0eb8de51136345468e8d5d1b5a366c001815d071233ec6f38477116e019c44e81930106359c67b8da281073794462960502d6568c6de94c700fa020c28684d71b2a34c436086c51b320c4c9f5831104d6365c15794e4918b13546b58d570a1a135c3628d2b269e357a45bcd9b000605741c4847700ce227445b88c513d9379eb0c81d699f7022c0eb8de51136345468e8d5d1b5a366c001815d0bbe00e4033889d116e23146c1961113db000c0ae81d71bca17746908d1f0a1a135c36086c51a0a344c07b824706264fac188948513da09ac0118d11055e10e4a7286290fda33ea6d6cd9b000605741c481d71bca177cad184330102130c52b847700ce22742838d21032606746de4477807200ec01b84771a0d366e618836d1b09359606e8a1514ae023cb304d1d9a3a35866b08d289a3b075cb0c808a9a2b075c04585df1a3a3454b088d289a2b075c0458d1d0e121c043c480031bca177c21984c31a46348468a87610b9e313a68ecd1d1ac3000c0eb819d032635c46b28dac9a3b000c0eb8d1d033a064c6b08d651b35347668e80030e121c043c481d71b06379c6b695a30102531c0c98da69bcf1d846274dbd9ad6531c6d24d83833a000a68ec00303ae022c6f28d1d033a57b26aed15503ad347600181d701163794ad18081298e064c6ae408b83ae572c04544bd8bba12f449246398a2e4f8a285c235045a08cc6f096051c3112f6211863888ef343cb028d148117075c2ef865b011619ac920408b8006075c23b808b01de392a045c1d7097a455404584770006142c670cda9032235ba285c7150e121ccc2b58bb71c96198c32d8d6f033e3894bcf86e519c230ca25ec4bd298e12f409b850b00060d245cdcda9032a389241bc0512aa5142e6c1808b03ae11dc33187170cb61784380850b0dca2bb468e83568a17360c0018b9b03ae11dc045889b1b5206547258e571c2e389441b823706a202d414a8ddd011e0c2c01d8d4f055e011c9fa850a9a3b02d40138d1c9b0704dc25ec4bd03ad07e60d781f8994303b40738d12986301340258dea976f32847214b9b82ba2c7e0ad8e14963b088c9218b9c942b03bc5db497383162e6a41bc7090e021e24ae08ce118cd1fee37187de88df1ebc3ef400383ae2854001408ba7a6075a001c00303ae177c69a960901150a062ee93468117572c6e48d831b5e08c401d804f008a370423588372b36370c2378db31b7a03c4045882b23c235dc0879221011e28041b68db129c62dd2045d2731b221fec6e285df2c2210cc68684a501160a02237c8371b82013c02285e10bbe25cc0758d0d011e00cc0879481106e013c2ef85e1008a37044b980eb1a1a023c019810f1aee566c6e193eb01ee1c2438a85dd048e47942378dbf1b1e15ac2a48c3092e7360c9f588371b62012c6e48dc108d636bc118803b12e61fbc41d8db11b9208c48aa8d8f25ad25ceacd8dc302a6379a41bcdc91b8211ac6ac8dfd1a1a03ac41b897302ae05646da979d1b8525ce6c18daf27d636c40f28dc9046200ec97893eb1b6203dc04b9504906f37046fe8d0d01d635646e4846b1b0636bc118803b009e011438486630cda196c2ee85e10e0236cc41986e514020a9c58e8973163e4b8470d921d1aee053417a82af034637146db959b0f5e1e241fc832f073e20dc1108db09c3723c46864e0da7d61c2438b83869bfb58ec2618dc49b7b36d46e487090e0215b43b087891b79360e6e48d831b6a572c38485e10e02566c6e187890ec236f49ca8aed267249ccaff4dbd8cc6196c41986e518cd360e5ad9605068e35646e28d83098658ea6c1d5f11b6d32ae1a895ac995327b46274ca38bba1b849644ca19ca215246c540bd8f92172a001c1d70006077405e96191b8902f66c88047017a1c24331866b0bbe1c04686803711e2037c0cd959b1b8a36dc6e18de522aa25e484a8dc109ea36fc21996091b6a1e2426b84a51b92057c3b08ca8897b0204ad144778bbe11dc25e473380a2045c399400383ae572c0eb8003142b4964ad1400383ae566c05e81d70cc619ac0018611a2aa13d2001cdc11b8611a46c18d5902b2285407281d70e121c542ee91f51b7e135c6558733022e15ac6bb85491942328c9e98dc90c22000a655cd831ab234340d18db727fa3712654c5dd195632a43058611255d36863d785b69b0735940eb4a159b82370c05e86630cd6014402a8abf1aee13d450a8dbe9acb044468ed5a3010204c255fc7090e2a014402a856a9577013ca0041d79c76075c55d91f328d2359438487010b4a368455f8e6100c636f40ca81931c36347425f80ff2c3e46ec3c44abfa3e616946d081d728d2359401381411a3a064ca4c41d7a7aa38ec55d91f30b4a36840ca8e1b1c56064c68e8e3728d235940eb8e3908d2360ca47815d157e04346fe9485259e56f26fec5dd0bbe151c2a4965b1c69360ea348d650e121c044bc878883af51a46b295a10f021e145dc8e61291238f466c8e0d1b0636140138351046e056c55f80b52b2a075c6fe4e2b9c6e03bc3ad94691aca173c0e98e392b421e043c28bb9291238f466c8e0d1b0a0cbc1a882372b2a47e255dcabb2a4d) (ReplayFast.packedGroup 6 0x1143469749110a00fc02288272a22245c490925f0fd2174427b84cd099612142d19157149a4f3c5244885881601c400b94d7043e1b7cb2f487793d620f40c5807500ee18fc41e807300ee164c2bb89db0c3a413401f8ecd0082065c7e0473d8e7a184c94f4875a9ae299a41ec07300e201d403b89c290730c742b8458f8b1e27fa41ac3ed08ed209e33f868712dd163ea3088350b1e28ec2048753156628dc8b183d1064a01cc03a838107120e8cb78972f12ce28f4343871f0f3e247446b93711465163e3a9832528c2102403980710082005c00e804300ea01dc41a8381074602acb9788390b8216fc2d585a50fbe0354227858f10e6468436f88269073518400c8017030d209e4138e50906b01cc00c80171007512c2df818684f71764476883d04f51f868b189a88faf1d64055831d0c4918a60c3946089cf02ac18e976c88ef095c3498bb2887b014c02887190e160e1a1d3c053009e19cc33382e486a7103c0338887299210ea13cc0f908e2139c8ce845084270adc17842118d8a11ac9b041fb9682030e2008b24814f5224055962c811b1e4c3cc83f480bb0a1c9d8405b866e3eba007c1d7001e07746bb400f83ba003a02bce0501c6353a00accd11a7a0394700400f801e075c38a87170bc2029c0fd81d7014e3644086805b001e09e40eb8d91001e00fc06e85e100be34d4071808d1b662bb423b8daf00ae005402a87a508e223041a740578bc22bb4001841f08ee0bbc6c8805f255a00fc33185df00a621dc0199461152e0f740be8db715aa0a5440183e6802b000c0eb8dbf081e372402b805d007a36c46c781e5002a1f844438835087a030c10840a783ae084c6e080a7001d084e0eb80dd06a5016e0eb80dd00b6084c6e0835381ca03c469a8db3276a3832109c00f00b6075c053cedd1b89016e00781d700b6017406e8003083e17846c8810d04260d4c02f8d35255a038c6d98aed08ee36bc17780a700461b8c1858313055e08ec6d8813b107207d21a9c21303ae003c13cc02702823712109c1d7001e1c5438b85e103f7370407280f11a6a36cc047805f29822bb4090826b03f6075c6d793eb1b62079402e80dd065e18a45ba41fb8c2e5202053cd91255a2b8202fc03f0bc2177c55d400f83f603a41d387d7069e1e940078dff1afa03a4701854903ae36cc06e93e501d2037c69e80dd0006107c6af8279032e029c6cc95c509aa4d32007d48103f6037c0eb80dd001e4fac8d38d34801f52043eb8477074e0d3c3d281d700b6017c02e80dd000621d48d38dc31b62363c6df840f0a9210fc1a98885001e084a43ad48103ae03748d38d76869f1c2438a834f0ad5209e0018ba10a7a48d46b895e50bc633723ebc1fb01d203ac0eb80dd1b8238048d39480874f07ec1d380eb03ae370407495691c010e9e06e930d08fa07ec07480df03ae037469a8db309d61b8c290434f88e256ca0fdc1d703ba34320ebc05f0006039c07081d703f6295c682847727d634a468888b71a3e103c2f883a71a1243ac685810d035a0d3c3eb843f102e56f23ebc8b71a3e151c2a48d2308fa544a1a7c1fb01ce0e9c684805f14ae038468281d727d6344423b8d29116e347c2f890eb1a1606b43eb8003081e013c06e8d07069e1524691847d11810d3e1a788fc874f039c0fd81d714ae11dc69480e11a0a4fac68888b71a3e17c43eb804f243a0e9a3ebc0030bba010c43a8a66874f07ec07381d701c234149f58d1114ae11dc69488b71a3e17c433687170bba342c4138d17079a2f2c1d387d690eb178c687482783f6039c0eb80e11a0a4fac6888a5708ee34a445b8d1f0be2000c2ee93391a1e178c62a47d79a360b34a9441fb83ae03bc06e866d0e2e1784380803f15da07ec50a93791bb2013c04793eb1c3e37bc3eb889b1b4a0f34413883710ea0d746b58e2f06720e9c0d88a88913717845768dd9231e35ac52d826b2055209e0fd81d7142a4fac06e87090e2e0e1c04788748faf03bc0fd85e103ae2bb46ec8a1527d637bc0f2808f00ba0374314d4fd104d07ee2f081d715da038400187090bba1c0423b889b1aa634e42f1880b118a35340fd88fb1a8618a4399836d1a621e2469f81b114d918a66a18d4d1a8e1c2438a8d2d0ad615240da8ace83f7038444d88c51016351c00181d708ee354c2f08aed1a72178c02f805d01ba34ec2f889ed0fae18a447286e31052298c13581fa8faf091c331866d0eb61b8c531831100460b9420587d693db35346a987090bba1c043c48d3f0ec233fa462c0e11136202c6a3800303ae11dc6a985e115da34e42f1803f01ba177423e9615118a34ec2f88a691181231602988c09017139440548c19182520245bc4e71015226e04781d709d649fa405c5dd0bbe202a43ac2cd01a511de23f8ca28867103c21d4215adee04ea0ebc0ed01de4c4c6508e01011e050470240bf844608d411b8231042a37da045c6dd0a41000e0eb959b03ae177cb0481d70116177cb088002810717846fa8aed1739000e00180bf010634741188d15044608d410a960b267248946ad42158cda196c2f08dcd10ea2d6a05fc0831a2a075c04580030bbe58440b594c71ac258141188d0f03263652041cd1503ae022c6f2889b0006177c0418e49042a58440b58d23298e369c05f8bb91b11085604181d70116177c6b684330986360c69140838106))) (q (ReplayFast.packedGroup 6 0xf4431487b909ce268a3dcc629094e20d41978c9c894f18a425389f88ae30c5ca5644a78ae220f441a82510d521e34345827b84d6074401f8043008a4b7c4c789db0d0607dc13d90ab1d4642b424287af094e46922b8c83d106a0944354807300e201d403b890109ce0fac4ed89a907fe1ee448392e5063a27cc2b8873b0e420e244b2c76711db48d44e148358c5223b44fc868b12ca20d44af4965907a23b44b284e7131e27cc18b873b07aa52b24b2c6290fa627e2476c62911da27e2480c62913f123b6476895f0fa624024adc1291f0524061f683d11352263c41e8317295a1cec4f948ed87de257a45bc1d100e201d41f783112d75016e199805a90eb0744038803f008601d434a825b06220a9a41ec1d112f920d65d9825b13511f863568bd48ecb1c9c8c44651a86a24fa314c1d10ca2245c8a9862912f919469db89da8c5350bc49f45fd8e4e1a149ad91b08bcf483c90f448f884a123a2c7d42b122e11de8cc91530802160a0e8c1d125ca11da13fc03f008a1094054827e8a8719fc393945c8a771a6c3644477931e11dc4ed895f03ee150c4fc858f0d2214ea2c7c83d03a201c4021804500ee26ec21287d313a6148c45b89ea8a87257c2c783e125f6247c48b88d922a64b8c30494d72502278a29dc83d03a2150c3e9853a8a8707dc020804307be04a43d78f8a8a7701c401f804500ee22142654477931e20f42c78071008200fc00c80170036010c03b825725ce27ac4ed847713761a54a5182a707a20b9c29d89f90f2620d4011854313520634a8489cd13a604a44df852102fa13fc7b4453b8cee1a6c01f804525f6247c47486cb09ee13342488495137e48ec4e64477a5ce27ac41e8041008a109429d89f908ee04a43d78fb68a7720f499b86090c16535c4f1448fa2e635d48b043db8e4a4d120e8c83d0bce123c2c781d113e61cec01f804507b6480c9cd891f122e23648a9828b186e14ec30494d714de293450e9749141e10949ce800322c2290c3eb899c8a77163c0e889f30e760f6c48b91530f760fec48e88d7123e23642f3871f24061764247826b0f361e34b6f87650ec60e2429d8901062a59342b889708bcf163c1ed891722a64a044f9858f07b6245c8a988750c1230dc48e88d71466299c50c91b724ae29021edc1d1091e1a1c4f9871f0f3e0f448b184e707b5123e4af92e713d6095c2c781d113e61a6c33c848f17660f442fe448f907a07444f9869513b64cf44dd41d193e6163c39d89f9091e07443c6807300e201d403b85e7131e270c4dd895f0a8620d44e686511351179e4fc848f03a2139c1f7896712ca179c4b7448f93f207444ed89f30c5207dc197826b0fc20e941f8807500e60cbc1d1807100ee123c4e147e183a2276c31481f70fc2235603980710082010c03a8077138604a47c946298c5227ca2a1c691007e01142a146298c522296273898e8c5326ec31488a5131e0fac390858f0e7600fc022831d246a15c465d8389136e1d9cba48907135a454c61b48a5932a0fac4d8462984d601cc038807500ee54744e185e7863a15c41c487210b1e1cec01f8045246a32ec3b389eb120e5d248a98c37137d150e24a85b109a1123e0398041008601dc2c992351f2242fc19a90b483a307444bb427f8f5e3b120e8c07703a201cc03a80711385074603a807703a2229446a8041008a123c4cb8a49025209fc212896b25ce293c31f8fb8891f163c39d878d0032005c24789990ca218a44da448fa36222f445188bf11b21c8c2128681091e179c2a186090252535c4ce48d594d62684528872b084a14a48d888bd1146516a452c4e707d6006400b818d13b6010401f80450f5e4c020e8c8a500e601dc2c988d503a229ac4d0827f12ea1ebc23b41d1808200fc022923503a23ed473a87af084a02a423b896e83a300fc0228129133210940e881a31d8523563d784e6914b010401f8045114a29ac2128fb71d8a068c09480a9223a26841f78974914b01cc0388041007e01dc452831d0ae2469c2c9923511da3b2c0ce8fbe914b12940388077114a095c97380230d265b6c28e898d025226644cf88d51325229601f8045147a256c4528998947b01040228a3d084a04a47db4a3d808200fc4b780a9025239da4c6c041007e011473b96d11f6d25de4c6858f14f628f488c92352f5a29dc97380a912ed2636039807714f628f4252803f0b2648d42dd8eca87b745cc3cf83db131929b6024935294d330dc90793ee92e329cc4b8899d03ee5e1a52dd15f22ee30da52bd461064a495c10f87572141293e527861d1491221644284d094771764961492383ee248a51bcf811d3a065c80d4a2d8cf21e8a2f9d2890caa17ca50ad055067241ca460d0131e2a3f822c7c58f13fe01cc038807500ee270c03980710032005c46081e3030e28543e685b4942b274c50a81cd127d2856020803f11c927b633c8b2691db010402288c491cb3e0cb85901c918301cc03881db008200fc02280770b7e162c4e4893f13a615bc0e69091213e3e042d288c12035231684996e11f0523060cb853d1d3922de28090c491371a5415348858922148243bce6d1ef2064c7b1482782b63e822c7c9ff0b1e209c00c80170309209e4f9858f10ee20f451687cf25ce221441389f8910b01cc03b859313f248d444283f709cd22161f992cd29a9209e91a92e7007e) (q (ReplayFast.packedGroup 6 0x21d4511887f085e223a452c04f00a240147a581b30ba9223e502894700d601a40ed861f039a3a7c84d88838952424a43fc5cb004a01bc24a8691292521d662d8055285e4a0450f81df130121ae8028f4b03c301ac034805503c23042421c05500a214bc42148398b96285c41c8a3090871d2c2b5483d82ba056c3b34839804a01bc41c8431092a01a400f8370907300940378a0b085e20e42128a549073015402791351e8a135c897483180d601a40f0480197d6483c19d47b9802e099443f42c7858e43da279c4f309de19d21adc0ab06b51c963929235189e15bc5684725958a2b042b98acc81eb03d48d3471f82ca4754a624713a3fe13cc41846f5802e47dc93046ab89c6036406a85210a36026435988ae887703dc9bd80d509220b1a064c1ad0279003640088830192003421d4683806e03ac3f7463f806e037c3f14571812216940c3451d86fa50941c044e7802e2264370863689b71dbc3bc80a48583118c2359130856700e401b8e62814f05b405342b1873202ac192951b293e4ecca81971284ab005cba9862483a319dc39f85732a89073e54f8aa90d3a2a6424384fb0cf6073c557878d2a7a4cb4553892d112a23a412a874903a21ae45408d370dea2a9212acaa9153219ec557932d125a23a455592dd1549073e5548a9f04aa073c5514255953e2a8c46697ab1539073e33d8895039e243455341d18d3a23a444a84fb10d5073e280889511d25c949d484870d3a1362068c2b9056e435a03bcf311e560ad47a14075802e1c4c94d926280e702ac1f4835680e3038c0748e5e80cb1d3495b404582a604f2021c26301a20282020c3b9022e0e1a01fc26105b90076788905f056e419a00cc38111f60e0a00bc017107200744d480190de615c401f4019802e139c1e881cf13b61c9433f879f123a235c00c838913e6073c4ed872500e601c403a807712c900fe00b84e707a200744d481d112fa09540e789db05820eaa00ec01725ca02ac020804323160fa40e7807300e201d403b895f13e61c7c4e993ff12421fa449f81cd11da174a00dcf1f056e419200cd2e5002f00744fc8017137600644af81d112fa263c032884313b500660e8807100ea0064188801d10ea00fa00bc045137e20f403281cf0cf6263c3c587290f3a13ec33d86ab090e01c403b8019008a129428e8683002e074406b898f003601d448f8917112a23a436586c70c120acc26d8d49086e5e14b9882b104423ca2159c4fb0cf6010402182b905660adcbc28ded1c5a35a46eb8367066e384213dc2e92bed0116022868280cb00644f540458b86073c2e0898f0e5200640e889eb12fa272449f89cd0cf25df49a089a9137621d44ed884312bd00fe1fa96ba8033263c13d89ff00ea01cc02283a3039e276c00c86090c7e26a436f86d5007e257c4ee92e2807f00fc02192f6803300643dc89a880331d4c35780730032223c4f18603080e0c940328380911f074400d80750bde088415f47b993b618fe33f81d112fa50c42b8c1d112fa0ff449f42bf8ea6101c96d41cf803a27e2022c27b0fa227fa00ec01d0d060744038803f008601d43e687cf09ce0c44151807500ee18fc0e8897d13b6263c4af89f313d618743dc401d8d06074403a8077003a0fbc96f87cd0f9e1ebc31f897d13b6257c4f989eb0c3a0ba487e4035833a0644741401d8f5e223c03b86830f9e00d4038803f008a007429084cb116d00760e8807100ea1a0c3e783110f5e1eb401a88a5007e005c00e804300ee1aec06983f1054e19cc5a2852309ea170c2294035914a223c34181d100e200fc00e804300ea01dc3e787ad0f5e18fc188938b006a113c0e783f1054e2d144f986830f9e01cc038807500ee276c4f589c3137615c44e641cf8b821a0a01ac07713521a0c3e7938b00e200fc022844d0a42132c2df86830f9e00d441e89db13d626fc4dd8677057d00d60e88035131624cc53589b9189e28844a981cf14a122de039807100ea01dc4f989db13c6274c4e18b651375229603a8073111e0e8c34187a903a201cc03a8753064a101c1c0837f24864754aa6488f8f9a1a0a41ac1290aee3efa02dc05b220e0ce47d247b983a201c4021807504d60ba40fb830d215d1a0e13d89fe8ca302aca9b45718c3a19dc02080452d16223c21281971f7109fe245920925e509ee3c681d100e2010c03a883d0d5209fc48083110ae227ac32883ff13524b94913895f04a20ba413d4651907a09fc480857113d61aa43c6865112be094417492e504f7276c0e8807100ea0c44021898f03ee09ec1ef90aa84f70f443d6827a8ca320f413f890113d6074403880750622010c45b96bb244e263c1e889a9120618a6949893117c915c64f9873b0c5224b447481d100e201d413f8311120220f4354804313d6276c33b861d0d920ba44af88b72d76489c4c789a907a215c2314c6511079129e055918a84ff18a44fc84a7106a01cc020803f008601d413f83d104e209d427387d31cca263c1d183351d4909fe4ed883504fe263c0fb88d5008600fc75380411f1601cc03881e3033a415a13fc83513b61a0c345883d04a21aa40398071007e011403a807709ce0fac3d789a907fe52bc4e1848504fe4692253c835094e0f443dc84e70fa6229413581d100e60104021807525be276c1d181f721520cd47c348a5894e0f4445247b9894e) (ReplayFast.packedGroup 6 0x1ae41308405043e51841129667012e0b92489c08127bd2446122824b06b52426342953b2661232e06782fd28dd179e2f3833a91430d243f3483d8b5e0454099476784e2038c11682b905e246a4a66473d848e090c151416fac3605ba008c0490022117c9a843ab82a61604967804485170f5c1d541d1966a1cf459696cb03a223cc5a0915305151cf659792350e7a32ec59985c11681074659a81d116622cbc39e85bf16651cf659a86c116761c8c2bb883d0e7a1d9c8ca8b2c907b14a44848911246e22843f494132dfa174a3b3cb390eb61f743a786bb0aee170c5988e211196174c0e68a808ec703bc3b38763107a4efa325c64d0c965ba2430c5c3029120463a08aa68fff4e5c255479daed612aa327d46116bd085637386f112ed084625587bb0f7a48f4a2440c7863a0d5a005c2350421002611388110ffe031c004800b042919060b69648895724bc3dd892f0f7a1ed42ca85cb095624bc9268be5288a190462f874324ae30ca255c92f249a2f94a22864118be515c63387490d2e5be435386a90c9e1d0c37986e70bba21a45b68b611312261c5a887930e6211344308a8716d6244c5268a492a9a2d7429984ab13861a445a5464194a219043ce892f148529463ce892f249a318a521c7bb0f7a1d0c52846418f3a24bca2b89210c811e764979457249a1f4c63087d30f7a1aa43dd874324aa2cf461a9257182919063dd8743249a49543dd87bd0dce1904354879d14852946354862f16c64a449778b529487290c6814a4fa8862f32526cb2917b2495c5f34a4984ca099c3cc8c6716c21cc44dc91789487339c5b79257195d29060af9520947b313c0c58ac4847308e4b7a4a338f261ab4345867493ef461cb2049f188fe148a4f4c2e92d0927863c7976e93b3124c20e48d3817202ec013943e8fdb1db405345eb93c227c44ec87ed13ee1f4c4f487cd0bd627f4aa588d2946302440c245eb8cee17aa510cbb906b51fb601d803d0fd917ae01d803d0c1617aa24ec1790939287e3e096e6943b06ec0a889712c86472a41bc1110309005e00b88369437005c63e488b802e222a1a1c0170685286600b8c98941f005ca054607802e181a504c01729710ea600b83a8940f005cb724a05802e5c824ffc0172ee927e600b970c93e7005caac49eb802e59524f1c017240d277600b90f093b7005c5784899802e22624e9c0172ac1273600b95229393005caab49c3802e51f24dfc017280926ee00b94509373005c99149b7802e48aa4dac017264926ce00b93269363005c99049ad802e48a24d4c0172611268e00b914e9343005c8a6499f802e452a4cec01722a1266600b9250932f005c9184995802e48824c9c017239d263e00b91b88067005c0194085802e02124c6c7990f2e06224c5c27504e23aa24c2c2a904ba096c0c2498187720fd24bec7952eed25de9a1859892eb005c23e929492e3054409d495f8156257a34fc03b0d3d1a06340970692df1cac4c2496d8e4e4cfa149c68f052524fe358893e926319c449847b9813a1ee24b5c711014d1cb63cc93d08187100c06144bd88fe12f224ec3d30e5910ce22d843280e70c7c0394043893a010a112c40514ad07d611281f486530ca4b91496781564f72439c0ab10e50d5e055835686bb02ac1ae435981560d6239bc0ab0e6d259605595aa8feb1e443fa495f863a46ba4acc0ab19f1254e1169586929b336c8e449478cce46d249fc4912e3d24ce346940e926319849c048518e5e51d2396c72d10a124363a193a4800b054c0024903807a564a480c053191123ee33d96e291db0d44abc48d59776335c59097891a0123361f283e315d522de627818b183d22be358850f0d1a12543cb85b12d6e132420f80030c23542c30843ab8fca45a418b95170c920eaa452c40b0d7a507243ac69123a120e639794828d13005cba9927c83c3013c02a81e10d12172424d84f50d6227bc4eb81e10d12015402785c9093620e4012806f2926280c3448943114a4a0449787e910ea28242a78a06914b078402a804f0d12172424d84f50d6e279a43ac50111491a26344894290d71cc43d946898d1207842de886a8f7f06bc77b468990ea07842de8a03009e01545238a0b115e297c35884f5116e2964244894b0d12260c20187bf125248dc0bd859a8d1322dc52c87410d42176c33984890f1a0e9c98a83fb05fe484c4b6892d0d12195c1298405136522be2de8a47009e015434d88af0d7e43a41d383fb116e29643a0935d146122de3aa96f8915f16f45238053130622bc9248a58915f1d04b778a30911f0a2c97e94ce90eb078402a804f092213d435b90e90b7a280c4a1887510d701ac034804f00a2076c981886a90eb252c523898314b228c420185290f7e24a491b942090d7073498248398cb2197c27a41e19072289c4ac886b1072015443a8a65144e13fc53c87e114ea25642e58053009e23342e681e110863d1c79587810be23d3a43ac839144e2564035804f00de29f451f8593246a21ac46681e11e9920e641c802500de21d4457894d111e251421784f91292109489a48af90ea22bc45b88cd80aa013c0288bdb200522de41c887500d601a402781db039a078478e48af90d621d2447c5cb092a01a400f802500de10c41b84213844e4da4109487f8dfa1c0c2b5486b809e014443548759072009403789471436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c80c4da7a6aa07ac9684ca5aa360a7c1fa4c8b850e0a6433a4c7598ea329463a84fb1915369632d866d0551368e3ca81490ea654326cbc371016d36567d48191206d363e8519127033e3f0a6c1d0690d8a41fa6bec65f27d935d632c97829ae335d46b88f829aeb5abc0d0819f1ced35c6b548e9e991f42147c281a31d41184e30e8613191d33fe851904f03223f0a0a6ccff029935b63ca80a5256935a614493c699e307346784197832e3a6a6b2c19d1cbd358618e835a9abb1b14b3d4d5b864e1bd26acc5552e612fde85590dd066e3e6214fc40722b105c614f81708ecf346c838905d17ee421478f83390ecd355e3c0965c9aa71e046a94a15942a3dc47bb83331ef12fc65f88d571f520cdc85e4b9397263dfa5f8cd57066a0ccc7c7405b80b6430a5c9d075066e41625c3c5dd17e22e4c6ec8e1f1c262e1c72748d18e5223426abd0b31f3e0ce48804d55809a012c0238f269aa712049364d4d807200f401b8e709a43081c0f58d209a870d8c38d866d1a85316e0268c5a9a7308cc1168f88829b05347a981511eed2e565ca81b1035a3fc25cad02d036a3f225c9c6c1172a13fc5c94c599a72577462c4d3f9a9a34fa68ecd1f1a3935360a7815b1fda1b147fb4d13807200ec01b8e64999f2a041748a7e94030bbc5008b0284ef000c1518d131bf2382413b8dcc97ef4234362908695bf13fc2808bf695bb333c56f861315b9352624884f49a870b8492142c188ba0b025b0c1b51fe923065b088c0999f18746674d418cc24d7a69fc14f02b63fd269dc7530a39048609089949a731874aea4d3783764042688d06f0d8a428a67dc0491a212d7e0768cfa918323045af8ef9037e3f1268dcd1b1efd32866508cfa99ff055467f4d2d876a1c6a694c22d04664152650c0f11941347e11a822d0466347c85c4d1d9a3e3472690c5e10e35347e1af88549a3b08bc11b90ae9a373dd43628f849713419c362907a970f0ccc5c3860b1711345631f87fd296d344602580471dd1340e029823b0109285650a8335066e415a12fc25f04ae0812651cd03194508ae118822b214d2f6611b8bd8904f2c944134d099faa06d481f4cf199e2313a0a6c15702aa05347ee4d05829e5392681cd03035e06b47684d039ea606e476a4d018f021f7a673d1db2e612d865af8b61036e06d477240eb8482091c1aa40df99ce3c3c06f8e9281c303840758d009563140427f8ab081d703ac0728e589a033a6c06f8f1881c3039c07780e11cb933fe0ad814f1ea903ce02780f3010933eea268f8d1e5d33c63098cf099f30904123835a99cf039c0708e5a839f073c54d4cd7955618745524885910a148a668c65d0cde133a067c0cf020d258e4bf82e912c532be35c96f8982305546084ca39da63d6c0d98f50968f13ec6074b43a8120bc2544c6c116862a245a34ca181c63c6264ec45d228132660d98fd2991340240da912c98fb451c2e7914898c309cc5814c5b808e3bca2f1c2730bc5315607180e91cb130563c287de982305640a68fe697d3053c0ae8f5697cf178438b820506b52f6e58082e916692f662368d548237046c0a44bd5856a0ae476b4bcb81fe148a50ec10d14392eee34697988b23059c2c84bb3807a4e0a5d0c7950cca19743c987d90fb61e043724b9d9b2235640cc8db68bef1e542fb4b758f921f625b7c65b0cd61332563ce9d0336406a42bc22d216d215642a8857046a089c868485790aa432411590e290ab08a411b8233219d20a60b38342827708bc8cf885510ae20344148ac702752db60a692a71a8128161928a0496d714a43ff417590ee06840ba4b698eaa15aa5b2cf13202206e47ef4b638332066c7314877a5d621da5b0cfcf202606cc7814b5f96be06f40d881bb1dcd2d7e46081af035a3bc2004c2b700112b165548aa315022a6c27f8ac491732a2c0e68b848c9715cc45c97908633192c18c4b5d890a13625a9c52b26d65e425a8c72f28b52d3e05585dd0eae532a5a5c997242d01d638b8074968b50ac48b925f2c052cf6a09920126b12ca635c941a964f0444a3d4b2582b205740af8f76964319ac33184f4962f025c04e82e088ff374c2789664811711fc0454861aa1a558a020d16328c20c94130840b0ea61af41bf838705ba0b94020816501ee21849a64af181564f5a570cefd201a06cc7e44ad58676501c58b4ad38ade465c19d4ad18ade550c19d4acfa1163ec40c89040959b04e498281ad03663c2a562cf1920c20adc8364a95958a2b4c54a4ac582f205ec5f44ab982f2073455c4abb89221adc27a4ab380a2014c1be4a9788ee2a3646385d28feb02a433e825309125b540be86c3917e230c4468841252612bcb5986c30fe9154e2a9838094fb014c11f808494df0734a0a817b2da6230a4c5c98b14f9261e4c38e9920fa068c7bd498794de067c4c34a8996d213ec5a74a878a920eaa13bc2770bc7178c5814a7da17a09cc75c4a7b8cc2196496c4a7982fa1ffa53bc5e308ce529a375c86706ad191e32386eb0b2d29d639792a094e742ec87f83371f4d29be5468fa694d7527c8f18a50919f10040bf88ce94cf02ac1f592709117127c4454a5f8baa24643d14a578a9a02ac03f82432c5a0d62528c31d07320d6a526c111030d292624485011311290e91a9734931305ec0e692970b35261e7bd81a11cdd25de0d18e94844b) (q (ReplayFast.packedGroup 6 0x26ce1e583f680e30ae468a405b80e205b46528d6318da01c40b689b300b61e542e087c11aae16d436094eb0626323a038c9b30d8231b460a80712bea1f042e0829f03112e1e7f481bf1e390b8e83581bb201901c63e489b30b821aec26a805b0f2a1b040ee8c6d1ac616d4a758c150626339c275961508fa148cb3d8071098246ac9d88b8680e3053471080711cf64c1c171901c99cf26cc187877700b6358c36094eb062631b468085c10b6a07743e4856d251a34446e992ff19ce2304a608e2099cf077454e8aa315424d5c213972a958b339c5628e6903423e62673d0691d26068c7ba4ca588fa162a647d28d014d31b63e6830e973b401488690d91e9600260a88008958b06740cf8eae93672b144d9830f0f9a1e143c087c50f821f2402d836f1ac61dcc9a696170d8253ac18991fd099653e49c882e11bc92b164d99635061e1f344d9805b0f0a1f043e48d632c2e0c3c9868773194a16ec6b849b3861e1f343bb87850d82358c8fe87c50f821f2402d8795158a26cc0b686410fda2d8e098877d16dd26ce6b1930d1366530406c80d504c60f2c1fb81749367358c98686c123fa31b43ca8b630b6a168c2d089b302ce563c6d180270cb6566caa749b3936646ac2638093170f586c1e583f70c0126ce0ba89b32e1e0fda5b1c7950b8e460c93e87192c520e02562c30f0f9a16ec3ca8ac50fda49f42e34ac59ac6016c05d830f0f9a1b04a7583130f0238aa4bac9751d7a064c81d4975832a3832480cfc3033a3b3a35ac6b520dd20a66858c8e806b386c01a81931cd11d9e0c8819d1d111bd66b28ee08d6b3ac40ce8f9a8c7b196c33584c88c23196c33584d08c0b360c8424427acf61b1467f4355a136448c0d08ec886870ee41fb42bb85764332143c31d06b1016e02d830e812b1e54b37405b92020254059863d0f2a1d6c3c0878529d64c3402d816d0c82531ca448bb9084e1fb41a1832f0e2e000c66c95b90106003c6c28357007a0a444198d3f23f2246a02dc901012a53ac31e805b0f920a1a090c7170e2a0482143c6bb0f2a02cc3e687850d2a1b042e085b506aa585427586050f2a0a1c90594d12b720b92302c7810d8246f4b9896150f0a1db435a8d3a86ab12441b8959b0c21073e0cc901c80b718f43e486c1120202543c2876d0eee53ac63687c50dea521c05991fd261a1f343c087950c02073cb98860519ce20a41aa94e702e232dc460805b1c32360c3b346f58166585c9a686f50cda56e492582e524151bd634a87951ada0294ab98b4a839f52cc0e746b584ae369c15241cf81664c343608601290e47f463694eb0f2a073c25c950102e2477cb1488c1050e1b04a0e805b1589073e6c781cf29191806b098b9c839f1b0434a8795039e4ae4143920b2c7a1bd4b098dc4839f344405887952c2607346ae8171039e124c27ec9db06b1073e10381eb02e200c401684fd0e35025618787c91202358c04a930d02da531c3e681cf0b82540c6fe963b1181073e6b1809502da1f24480930d298e1b04a8181cf2966230219ccbf706720cd48544355850e0a6430040958d82358caf794eb0f9a1e143c089010c7a1e5498685bb297e58ec05b809506aa177435a97312c3605c441482991aba1f2446043559202358c05b802b27120254b1d94bf261a1b04af787850c7a1e543e487c509ea0d544ba81671bd50d561ac83550e2e05c24bac9011ac602dc04a963b0d8257bc01593890f8a13d43e48781005252fc98694eb0f0a18f43ca8207170e2d8a480c63d0d821f243e2830f29d61e143e68d050cb61c5c336866b2b363694640890106b205b44ba84cd02da358c98694c70b7637fa682c30f0f2a1fb418787cd1ac618f49868d050b6a16940ba4d058c7a358c9868d708c7b1b0471785dd0c7a3414acd87090f92358c18787851bae36c4b3694889baf1f2438487172c2a0e026d8c29b004619ac38b8db101220dbc6cb463d8f0218f2682ce2f2b3619ac32d87c91ac60c3ca7587851c5a05b42c5847d099a05b4011870904d61e54360930d291216ec5dc8dd706a2003cadc83111b8a0abc6c58df31bba341472b4e2d8f9238bc011959b0cd6196c71696152c2e133418787850e2e36c499c8e2b9ac64c3436095ef0b7638aa62dc04918b538dead3818907d2081a31ec48129e618f271acacd1fad38be18787771ba638b63e4830f0f9a1db43c28ca49a3f0a5c9764d1d9a3a347c854823121c5339e9c68ce69c573884688cd11213538869858f6d032639da6e9c1671b45016e1aa88b91c32374c02d4b63ac761b0408d8dea90ef3dfc0d18e9a82eb05d443b8b632e7e3d6a70dc0351ebd386654883dd1559385654881cd178d342e73c8ebf033a3eba683c19f034239ca478c33711711e1e4788d0d0f0e341c0c88d0a99e333c456e4e1395160f545484e1187aa2a2a706c1a11d19380e74f819b2039270e73e819d1eb10a7614e828903ce270a700cfe9211606ec80e4dff83fa3712068c0d100ed35761aa8a8b1aba2fc26fecaa515322a7c5508e55155937d6ad08b209bdf1f246524dd7814e196c38b866d1bae36f26f6caa70c162a926f5c8c1039d379e1ea83e317a13796b98851c9bb306747634371816202cc1b84d5d9aba363a6d8c35b1b61375e1a882a69ba722e497f8bf107c61b145fb4dcd82b647e26ded1cd1b6332c41fa4dad9d36) (ReplayFast.packedGroup 6 0x43c4738c150f2639642ab86c10c6e393c2c2830b0f5a1cc48f38be90aa2172c5a389811cb627e47064981ad7a260272dcdfd1c1939663d78c149cab0b3c2064def95be360a24bc585182a239c08786911bde0a5424b4def982a1a442c2879311ce043c5f4c4972aee20fc01595992d1926061da8be907e1125e4c084ce81af125c06b4d2d811a34b41fa4c158d821f6c60a87df0ea215646f74b158d7a4e1c58a4e4f8c6e58ac94385929c771f5c1fa498189265b5a473c6c1021e11f4abd94f10922260434885c31c7a38ec3c984e923ce347c33a83bb07e2239c3ee42c5858a0b3c33a4e3d8c6e500ca3149818d82043c23e89812af538ee398859297d30bec206410f97d2043a71cc5bf0b691ec63d8836e9577113455d4c79989e062c63c4dff82fa2daa0f7c1ef006523f647e813d021a3d6a6d1ca9115162abc5538621150135e66bc8f171fc606e480b4d799af23c140d98fd09af306bc0d68ef29abb1ebc2dd4c9f846208dc42a835f2151032608680c897d31ebc71c85b4979716fc3ed4ba18006107ca7686110a312d8608b947a831b14bc8c1410f831a043c36087dd0bba18d42e1920d251906360c6810f0d8216fc3ee442794120e020c6c18d021e1b04b66418d821e2d842fa87950ea2029cb1581dd0d8237fc3ef8da3031a109a5b0c10f0d82483408786c10b861f72519c6c51c95209e0aa8826940f1d6c2f549e98cfa27a241bc097106d03260a780c893e719e4b92463f808e18fa16ac09905a921e607d887893d704746ae429f8ea60a7a4dbc15517d126c62ee8a3292d71c2c4b543c1878226da109c04b042519763aa8c9e8c0f10144f5400b81e2002a2afc797140d060e0c189f2896b1d54303443596c24422087c785096a043c5d0874b014e161c2af928c821f1b0432e85190b0a1d2c25a85870abe54945e5852300f601a407c810f0fb61e542a396351bfe13545dc962d1b1636a46e2909d1a9d043eb1a8793014e10d42f089b1004608140878a01194229fc6bc88f18326349232ec4b50d82161432e80ff29da38ac4c0465d896a161432e44b58aa223c4a6d84b50e96161c360855f1bfe2e8471d928d1c7938ee2c38e3a9c7b1c6c0528d5c9c77157c2134e398b7e38de36087da9c3737f40c44debab020fe269dc741245d23c62c3855f096a07746d1455383122392260c9db0e3507ee0fd80c307fa2f4a25ac6c11bfe1d2c2c2855301fe53b42de84b51bd6260225ac6c10b0a154ca7684b50e2e19b433184c106b60a6c8f194c105be26041f587cd081a29aa260c4b50aa6077426083f9053618a670b8dc51ade23c46ee44c1896a19b438b855303ba37943e6802307e20f3c1fd81d509ee15b42ac8be5194224bc3f485d1154512d636085850aa62f2c26094ed096a03fc69d87db0f2a1aec3144d3b8d8216142a994ed1796130425a80ff0f2613a4314d61b1a75154e2c286c10aa638d4314865b0e2e566c308835b110a146403d85bd1c6e2f9a314ce350aa61b042c28e1b07d618a40c485bd0a31386e71a86c10aa61f6c2df9581031118a63d683eb2d72062424a86289303170c3ed48e78e961544b5e455383ba1b040468e350aa614645f785bd03121b041de8dff23cd154e70d8e350d8237fc3a588e707ea26046fe83bd0aa5239e71a808d0d8237fc3a587ad1c7216f424888e709a138e671a87cd0f5a1b046ff874b1c3616142a885cb1bfa16b43bf8629886213421d6c4010c520eb271ac1dd11c938be02680471e8d38b61f794c09c5705b4a4483ef2955389e3c980a69c431e8c39393f68cbb05b4098802f086218443f6865d0cde134270dd59b0c21157e3c0855e93ef3c747c18fe91d3e27dc47e4e0d863a0fc2701c7510e961f726ffc7a90eee1f7a6fec7992819239e27488e69bd759d4011818c91cf566c473940d031d06363c980a501221dcc1f6818c9a7734ec8d54dd98ce607c44cc4d299a52414c117906685ab0b548ec4c979bb23eea309c613192d3796a598cb72c76530424894029baf403480f86c520312e265c4907485f70bf417d8084839f375c0e78f83032a3db20e7cdd7033e073a6ebcfad2106064481d4dd384e209d47474db19c4e06546d54b4780d257bc0f04adf95be2d1a6d3d02b1ae1220e4418e9e9b07360c84d4da38d6a1d9c3628d111b073ef40ce8ec8884f109c5664c97992e324a52ec111031921e652e887898ab1204902490187ee0fd414d835a8ecf240485140df98aa037a0cbc1971ed21d9c80c4197832e1d9c0c98e72832f065c7bf4bf787b20f74584433986722fda6b9c1730b1535ae2d293da9acb0cac0194d5d81220ef40c24d57882a14e2090c0b1024234ea69fc49527d134ee34a828d0ce900d601a91649a2b12448744d0bac3646aa19cc3391f2e0ccc7c34ca1a55a35ca62ac0ed18a92d7e5af8ca099330cdc5b64b9da1f22e740718f4a8013038c0044c6d98da342c0d78c989a173c1c0d68ef4968f2d1c5ff4d059e3e407c0dc8fea859b0b348ff497592ea380c8414b9d973a43e2680c19503223eba67fc133022636f2673c1931d91329654e8aad0bfa2a82647c2952d1d2b865708c8f035e06b47754c8f9e1e06e47ed4c6d9fca3c640dc901891cb38844724acda0923ef40c8909a8f7f579c6b542bb9532140455140d19c6a2b343df930480ef034403b82bb21e9))) (q (ReplayFast.packedGroup 6 0x161c3a58585075e14bc43983f300d216fc01285bd03c2146c3699183077e4702012c5850b0e0e940df874b06060ebc297887307e6007c05a80250b760fe424a8799050a588c36d959909a50fce2c183f8875f06fc3e885b5060606fc1d285870b0a172c358958107f20a5c2c191d309c207820dfc303037e1cc4bab8303037e0fac08786e8837f2f2c0df42fb8e9614bc43983f8837f0c0c3cc83a50b0e1d2c2c2810f07a215b41f9829507d2029cadd85b52ad21f6c47293032e12170c17d91ff075e3c740df85591fd10fce6f5830386061f341818795074a1d2c053956907ea0fdc14a83f30a5e19421f9c5b50aa50c0e1f987d307e60e942c3858507a2150c1fb82ff119d0c0618083030109233e2c189fb135625fc94189de910b160c1fb45438a860fca2c1c305060e02121f9c10f0b0a1d2c2c383a507e61cc4ab48b470a5e189463595bb062a27bc5e68aa9182a260420085b121150fce0878c2507a2043c1d28c690b0e16145378583156e50ac5e6891708ee25443eb82fb07e5160e08783d118d22adca158bcd14c6245c8a991990b051e7e0878c4c875f239c56543a5874a1f441d285bf075e043cac086e987a22fa21d7c3a50f9a0e9408786e9075e1f4461246e98b7e0e921d7c3a50fa2043c1e883ae8b1f102ca8d43af979a2aa46348c4102fe33921d2c3a50fa60ebc2c7856d119e307c3a5852f10e62a746148b7f039a24642e94681953a2f0448a8c28875f0e943e983af0b1e0e941e88c5318a22a8c393868117fe16f43428c0f0f3e121c48f891722a61ba45e387772ead1ba620086e92d3e493459a92ef18951a061d78aa318a2314c2c7852f074a1d2c1e884950d022f1c4398b3707f22cd4b1184030d5a312c92689290fca4bec62446818802459a1d7c6810b1e14bc1d2874b07a215b444283af0b7a2ce45a088730f2e2e3c2dd81dd014e4bfc4ad4b39967250ac48f8917124222548a984770fd22efc9888bbc96732f4460b8c0709f2174423b88c6875f1a041d2858f110a14bc3a583d1092a31d41d78873166e0fe4b1186ad17ba50ac48b9153285e4a0459c4bdd8b1e1d2c29788730f2e029c0ee8495074a2cdc5c792ff167e04a42018f7b0eee34b21d7c3d10ada0ebc5a0d15b28550ebe1e88bd1182e4bfc1fb83af2ec62cfa442c3d10ada2ab4a1589210fd2221454c85bd22be2a6a442d42b122e454c2b6868d110a4a0427b8d03154d1a062c783d118e21c9c5a08c090b7a1a025a0c74b0b1e14bc467887317220e945578797092a1a3463a81dd014e0fe459b8c1904b607340948b41018a3b54a59933b01b2133496082a6919f38ec2c7468198321a1427c879f123e22343408c5c8b1f0e94467858f0fa62b0e60e83d118523834605929118ea308c6f78bf88b1f0e943e983a50b1e233c5618b4587a22a84622942b122e454ca1792811666089461f4ac3874a163c46783d1149f293c5a28ac31c9e4a4463a8c631a76301a561d2f3247a24bc2558403167e08949408c62949f2ab46528a4f18ea393a467cc2b07a21f4c4678c468ecb1d9433f8cf4919f31c471387650cfe31722c7c3a51c56163c3e988cf17ba2b0c48a8cc0919f2a745e088cf1851163e1d28e2b0fa6163a3cec3d118a22d14551458f87a21e745508bc50b1e31123cec3d11c7a393c63a8ca5168a38dc3ce8c06994b329454c4e4f982e2d1454d4e3da5e648f449084ab285638de556840117a138ae1d287d3074a150e2b685429c4f31c46238c190bfa31d460446478f46191c3d04e0d983a293c614491992324fe26ffc78d0e824df49404d3b8d4234ea6f7d2152501340e356862f0dc931d63c08c558d1a5d9a1cfc39f0109150e5e983d107ea31c462e92fb0fae245c92f891d114630ac63887270b6a311c29485432afe14fc6048c19083e2eea527d23923021e821d2c74b021e1f6c3d78e2718aa0e940ee8c25189a293cadd895a98ab043c1e8856d18d62a5e5e68c4d155256ec54b4b47821e2d1c6354c1587a230945e68c4d1552300c20095bb02f22ae4aec8b0502520fbc5c54be9984a31046268aa913f22e2a5a3cc25179a310455484011bfd2c5694788c6956f043c6354a6f98d231046358bcd119e2aa2531cbcd07fe2cea4fcc12914dd239e5478abd14ea2b5a442d3332855125e01490f288272adc27c8abc821f1b0408784130bba125c62a88850f5e177462c8e56910b1b043ef4497821e104c24b85850b0e22144738c8f0d82008c18585dd259255a499c87850f5e27e49a48df493f3000c20f8e4b18ea0bbc478959f298e36a2473c003083e19ac32d87af099122163608413021e17742c292c9092e000c20f93391c6e221464785bb1cae392c692924f25552216001841f0cd6196c71c84c8892f043c23e86c12af6170c24b44cf86b60fe224bc6c1021e11f4abd8413020a000c20f93390cc619ac33687170cb638dc0118e3d14c60c2c68187af110a38aca60835b275a0b92209c4130b861b043ee84131cb216f40879569182a1e4c3a58731014e125c64785511c36239224bce59092d104e72c84cf0b7e155c60a8793021e1b0405395690826323c4738e4f07da154a473cc150f9a133a209c6c1021e30542678e590f26239c3488b15107e104a267ce590aae30543c988e7021e029cab489f9052e0a546f78413899e132c209959893f3) (q (ReplayFast.packedGroup 6 0x54ac6b845ef985a2f1c6298c4d1892307c5ff8b010a4e1d0c34d872b084a17bc5c287b7125a2364b8a927a8bdf17643c883172d224582247cac90e6222da1aac5c9091e26740388355153e306c0e6909f0aee30d443586930d2254ac57e92f517f50d56038848f133a06040bb85ef0dda198434986912a5635c4a81873502622564040891300620d544e482bb10e6073445580ab2c4a49c22f7c7d30d162ed457885ee91573fa484b8549213d20d65da8c1b0aee30d2402d49b07b22baa3b4c57714b51c761ea8b7c8a7f2d54256c31d0732508c3a6932e891f01c424786ed0a7e30cc5e18a9f185e30e434d840118362f9449688d9111a23a425646ed90d61f72256c6930d222bf45fd84250a025afca338273095914fe24780710fba21ac34986910a7e15bc5e08bf9153a30ac57d8401157114fe37687430a7e24bc3f4909f0ba2073415dc2bb15511bb66358c2b18ba3024280872b084a12c488885d08db71d34b5e453f91de1eec5e684011551123e2e480710fa649c43818bab02ee02ac38e853f091e2ed42f7d5d3213e17bc45c462b915e17322f7c1cd155620d454e453f97a630e45c88c2b18de31743c883170a4e1cfc2ec88ff100a22ac304860d2336319421b8ee30b99123e3e98bc3153e30d45c084010e760c5c29f89c715fa5dec59843a1978e314c6288915154501c63ed85c900e20e842f78c51139217343ec95550156307c499848e8bdf17243b483a089fb0f8c5c243a180e2172436d87d918a2314c5e38aa30802445c206862b25de2c04625868704a61a8437640718b9213f42f7899d07421e5c89290830b9e05742d685cd22460e9426a850f09ca13ac37186dd078654ac88f8e2f1e7a43bc89391171d7a117c11a8070874317bc2e484fd119e1f621cfc3a1073d233e46680ab13925552466c8cd16120f7c5c745ef89fa1b04463912521061f640ae85cf0eb6448c37186dd21de449c076846d0bde173487782350eb61b0428784e509d60f9c3f08e2f1d7a17ac9b082731626478c86048c797ee2bcc1f28bd0914f449484185cf2245145e28b851501092206040973889fb172427e8769a48a173227ec26b0d8213f489290830fb205742e7875b22461b8c36e90ef224e03b423685ee8c571e5c2e68769081917be11a82f91096220431585ef055a17aca6c911e910b08c453b485784b200ca27ec7d90d1e17243cb85cd09361ac4ae689a119b6215c97f877f256a044426d84fd07c622e242bc40d213e422c0fd8a9d0ade2a7a404c56f114d1e7eb81874d2e224b423ced4c52f511d9608892b48deb1e5c93346e983fe153231fc7fd0c7d0d561aa952b20911b6e5e383dd18a10e9636783a48da71a3c92946ab9b8e064c693462993863fa22fecbcd02fa31022c3c6f51e390ade15b82b505723bea15bcf03056e409a2a9cbd51f2a0adc76d44d18d1a19cc1338d4109a2145c8d5453faa6645aca2b43198a520c62269c0f90d550fce0b99278875f08cc42b43a58dae19d21c6cfcb1dfe06cc8074353890211f4372425584aa3802181c303036a06cc7a14303a00206dc77b425584aa06d40d6904084ab3f5c0d89000837f05b4bad40258b0a00940df8255060616fc2de87af0fa62e840f04255837e009408783d10ada0c0c12a87d30d1216fc54b81d4860706fc01285dd0b0e161408787d30f021e143e681d518be1d043508303198a33ac9d38ada86070774001803d2b7637246da8467046e15642aa85cb001e36146bb8dbf09aa05441a942558f5e06fe1d289d7037e161401285870eb6043c12a838d060509561d281bf0b0a0094ad186630cd619b438b865b0e02161c3a585b50b761e043c281dd09a609542ac85bd075e4ce41f986e30b0655b45b1835a875f16ec331865b0dca12fc28b87871cc2009c06a8ca115450bee001803d001e362c02482fa874b009438b874b075e0e9493e853f003e00840c283b92589150e0ee86288a7f00941d783a5037e16142c3875b021e0e3634487810f0a0e321d2c025075e077429f8051009e16941d2453f8b7600940df83af0b7e07542c295a30cc619ac33687170cb6177438085870e960f442b687810f0a134c12a85bd079e0fec29f85d109ee1b945b7933907e6160cab694ab06b514fe46488c70fca454c940916d24aa32b2269c3f707ea221437284bf0a2e0a9c1008084875f00940ee830300a2013c98183a59942250a181c5b5004a07746e292ff03ae06fc001803d0b0a568c335865b0b0e1d6c08783d10f021e143e88e571c2e0e3411b815b06064ce43718ddd249e132453b8a0d149617f451a438d9cae385c11b86630cb60fdc1fa888504d60cbc3728e052a4a37140ad940907190c0e01281d5037e0f445618a4f16890bee0a8810d2e8506fe5e5810f189a009408785b503ba56ec6e24025804a1f4c0df4025804a0e942c38585037e0bec4eb858285f70c0c2df82fb075d123e5808b8517fe123c62443af8b0a161c1d28025037e0fdc1e882ff0b06260c53089ab14ca4a0c52a4303804a043c18187d318990c0e0128c1f004a06fc181805314c2291c97c8a590fa230045324303874a16142c381bf0b061f440128c3b0ada00940df879d07a233b467e8765163614a43938ca726b22474451853f083e33d42128c8d0b6a2eea142d293101106fe3cf8025837e1f4c0df8303074a) (ReplayFast.packedGroup 6 0x41a45a08f789a5b1e64ba64b4180724a624dbc9b71681349e15c93609a3719ac32f4d19aaa23eca680cd011d21237614682a10ce9092614a88dd04925e6a517cd712ba625d2515d04111fb422c0c98ec0901b3b2c0c9909e8fe7313c0c58a2b145e1fca22ac45500923fa222acf83213e3fa401c8455101a23f2684c5cf1f7e06448254d078d261a44a954c999f7e443c8638c99200d33d678e90631fd241e4004906e96db00e401d8f7095b73fa456d907916da3e0a608c9b914311816048962b23550cd63028b89066a346a5a0cc111682054c7a940618ec20182413c82719ea451423391328a1b1b14286419d833a39d40c98f6a833b06740c88e8a9a03340473381931eb934060ce81911d01339601c803d1ef9327e64f900c976b2ed46724b25964a4264232908e964b11a423190908a0f141c413c4691a01055e4138b2502ad035e8fa80d7099a01f498d4ce199c24202660c03900763e2a46ad081198240e219fc33f11a9035eba380d70999340e6eb8d1b033218120abd07702ae056c7c04d0188c611ac89c4cfdaa1e3c8267ac46508da44da662ccc521d933be83e903503223e9a676cb8507aa2f1a0aac1551ef205648404ceb88d2118c88d4ce78096011c792415582ba05547d54ce59b2a41fa670d77320712e966cf8db90326346243bcba51a0e21da669c1fd1b6d25de4bb8f76998b440c7fd8f3b0012434a660c1931d7532b67b081951eed329e80885cf20713296acb8a5505723c92637d1550ad52e967d48ba518dd327e0cc8f74992f325c6d6819503423a2264bceb9206e064c6374c8d8c2e04dca44959d2dcd31c60118c70990f09141014337956e0cda5dacbb5032a067c7b44bb5a03206647bf4ba5833a3ae25accbb517492d56627818b16b125ce4b98c4e96732ce45aa4c7f809a011c79a47f388d21fca63ec04b008e3c8a63bd0311f3a06448394c759db20644780458188d2160219bcfab066e42fa638c25b0d2635d46be867493270c3c84f405d81fa0174a80412fabc61f9c0b5812f132531be84d87af20fd2ace18780708153291c0548b0e874701b403583a315652a369478a8c94eb48d453a4c6589fe2b4a631cfbf213e0674765464baba604d429b918287ff13fc325428587fe0a14b7f4805a93620145b84c6199a6310262fcde716e20f745c74c5d83223b8262cc2e9165d30fe05c9795017530d603c8136985f41bc81781931d61306683c96c71f452f76b40819503423a0a4c9c387070257844c947459d66516483946fbaba635c2351c8e507724c3a229c03108a5137ea988a5088731a8c21c889511c2137c37d87448d8719f4129817d17ba122405486c2982b0f6457f4c0785d22cc213ec3d915f5094633e82e904a209f23fac3d90fe9176e2ed8dfe95ef19f433d8af69133518c44c452b862e14ac9fc478b843e527a295c91724be24743c5852b2a5930063e688b68c9319249ad4bf78d2a05c426646b78d6e5a0a5f8c32519612fa6b3b8386887b10f44e9495f87320fbc4af4bdd8a5656a25edc18b19892f6664b909697ab0984a1e4bcb8afe0df25dacbb5032a06647c24bb59ede067c80f4ba5a07a34048424ba1a136339c8244b9f99c237125cccdc511e236a25c3d6131b6d2df647287af02e92d0e1198b4296df2f6c6264b6387da2b225aacadf18990cae621861e86430fd41fb832103fe0d6a0f8c265065607c25a9cbc718a60ffc59a4b4788722d4a4e5c9cb21c9199e2d7865f8f2e197c33384952d2d2d165598426968326dc6088f8096732b7c60984f91805277e4ef8f7a963708d464f4b138006107c5b74b0993a616ba56dd0791f060cdc82d46ff98b2315c37f8c6695872acc1c084270e32276255bca150b9e2fc2523ca47156d2ae604080790a410926124878895072ab454f8aa115322a0c5454ab798ee15dc6434ab19b2206f469a4a97952e15dc2b78ba4952f2e642b98b9e93bf3b540de8f5a87c329fc55683e11515104e55884128377277c80d908903763f9a39ec73d05460d2c1d14a77a836026a537c7010e121e224e5ccef2176318475b49c5938a15bc4e549c7938e42244e3901b037a3c6a532c1b7037a4072531c2db24d2014c2af4a618c5e372a52ec74d0f21296e162840c94ab0ad41139596949f1bb43ed49f1820a1b844f84a4b8cc219a43724a478ae615bc63f4a358dc61f6a506c1af035a3bba4efcfff1a11271e4e3903f035e3d024e3c1b1036e3c224e1c07d124926860488a5c86070c0c5c3974a87631ca418b83b0902f03fc40b83e6933b26747a64817a7625342022d01d213e3fa44559097212604342198817008926767a585cf1e3917be2f7909e93031ffc56b497f8d225c9a3bdc6fd0ef5246624a849b0a31244e3ba876b0e3523fe07f94be91cf01f4bae48cf88c244ea3c8c0ab29951cae2e78dd28d1331f4851468182be2f62316d7932aed17be0cf8fbe8a7f1cdc05243a18d66157a1aad12b2252173c84540718b920d5403887010cb61ecc34483a086ab1724038868906aa0752247c62d012232021aac7010cb61ecc3408e251b8a394497f856f07ba2f0a038c07106aa123c6168c3b18a6307c3a1911910d61f4c3488c4d17fe1a6c917448f86aa01c42f7899d091e307c88c886b0d2214fc39545ef86aa01c424788b710d61f4c34885ee8e6b2ee4256472baba6)))) (q (q (ReplayFast.packedGroup 6 0x1136009821d03ba31bc0e784130f2e542c2d0844d0b821f243e28d5f283a113c8bf87cf0947146424ccb391769113e0ee8c5f05822e8c6708cef176a1c945aa81bd194d1136009821d03ba31bc0e784130f2e542c2d1826b0fb21f742e6869322fe1b04ae686b10dea10346eb81712d2e0964a5484bb16be439caf18bb509ea2b5c6ca81572c96154c5928ced12f60ccc4c844138b461e5c9b9830f27e658ac45485570b7e1f643ee917f2b9a2d3420686ad0a39087604683f500461ea429f978f0a7e113c1fa87a90f5e1a4c011808d00260774472829505360a346f2821d0f921f043e287cf0b862374b0d816f09462b34226841300a2158c38f871b1ab62ce2209c1dd159a230451e841309261264af095fb06520e8c34480332c6229d224cd67b15ae2b6a226c08d03ba004c472961b26e658ac454855515865a5a10ec69300461f742e58e0106562e7445a86d32c36439cb4b849900fa01ecb15863b0eaa492410e950d13b90876924844d043a26e229fc44f07ea1ea4011808d0b92287c29f44a391ba586c251453f811a0fd401186930f8a077400987af11ca586c46e87c10f92113c3d485c70542126403c95e306f62d12227c3f50f521ebc011808d0026077422787dd0b7e1f043e285c12dce239448c82a1159a02cc59c444f87ea1ebc3d48023011a004c3e7844f2dce1c2c2d7849b18ed113e1fa87cf0f5e1dfc3d48023011a004c0ee88e5051a2e7437a884703c2173425085a9143110a60138134884f57342068bca866f12fc52a401380261f743e483368027004c1f881890b5a4cacb5c81dd084e1a2c3d98a2f2a561dccb3a807d2929109e5ba87d9066f1f04ae9801307e206240ee8c6f14621dcc08b811d2d4d004eae981890b5a4cac0ee833718de004c3ee87df0b7e17043e487c5061e506c2138c7f0bde20d467644278fba1f143e081dd01fe022c30186ff1b1d004e0c481dd066e31bc5188117004202442d685ab26565ae44c6868f0026008c56487cf2b9a1bf4206842900e216f4333887f089e14fc2f7865d1b2e578c213465dad7223fc36e8def1b1e2efc38e85770eba30ac597865d153914fe2069117152607ec54e444f881a2d4c676911688531f3c20686fd1462047408b93730701004e0c481dd066e31bc518811701224cacb5c898d18be2dd43ec85bf0b821f04a5992a5061e055463f84290ff623fc36e8de31526004c2528d8f089e08d429f8003001e240c70e433787ea008c34983370f521f744d8c7c10f8a35b219bc3f5004606242d685ab2d7226343e787a9136228c4048828d00421b4c19b49b1931a06242d683f5004657343e7840d0f521a4c1e885ab26565ae40ee930f03f60e8c64f8ca5143202744d88da2994b1c946314c9f87464dccb0b830f27e62864bb08ce498eb1b4468f464b8b62192a637c1750b4a35c25d1cc751e25295607f8c6f09d25a5a2a9cba301e233bc0aa8ceb19ce329452a822d21490ade15b81910aa50ad615b8553056a0ae40c88f0c993b3f340d98f0098ff445c4538b5596aa28f2301c0ff237a022c3014c778eb217320d8c1b503623f3254bd07d1ff206b481a4a7394e6445454b897298df12fc28c4c67826a00bc5a24bdb839a19e452f4b55989e062c5aa83fd17bd2dde6338cb917b5036e06d979501b124663cb891911ba205a22dc45b08ca39022bfc57f29852d06aba8220909f3ce47fc81b92069211e93e86f5100d0cde50c85cc8667285463b8337156e065419990228ccf566463742c181fe3514160450d82ea35140e742c1a4fa199a000cf8d09760be4427889d16b20b042868f8d09760be442387fd25322d0401c803d00022ddc0e68d18897712ec64f8195033e3d7a56ec04d008e001c63f8cfd1dbd2b5e69482331a7208b40c89020959711ac2348c9c958f08cc11690b0957b292c2fd96c4950b07345b2400980ee00245424a8f822228c253acadd18ce2b2c5478ad714ea2af2087c10f00b5235646a8ac7034206547454e018d5e1ac42e54dff8eb20e0a6f7d1d708a1357e14c80fd0bee5a5c69f8c8a9a07357c6d981911b312da62da8b9e85430a842fb88dd1a7e5a5a226c44d16d132660fe8a0095b72b3412a8adb1932173c51e4cf196b233c46814d498d621c1c38485652a1635245a648b3936a0f3a2c0c46911661602656c0810c7531de6568c76979f0ee41f84bbf971a0f545e7471d8e3a2efa6f5c25b276128de114815114d906760ce8a369bcf1c0c388870b0e2a5b9a1f9c78507e5375e3c980231b9703f46e5492397fe2e1458089231891374e11b82312161372e02e96969b7f1a3c1af82a49b5b05ccb524d958bfe372a67ac06b13712e7634587931b291df693a9116896f04dc09a80790ef900265ce800919e9128e25b84a29b3f3e8c83c819f22090026a39899d0b9e401c86d8009221d3656367816f81fe05ba6bac6cf102d25de7f48e7d03263f5a3a2c7451cd625da4eccd7513b23a526bec5cf20f935d60ca81a11d0934ee9f3925901f624945a64cad995a067cb51497792ee41ca1e2c68d00fa01ec03489252a0218ec3aa83c5031d27660cd900e83df01442b185690ace27640f7871a964b2c942318195033e3d9a679ccf329610f161e289b492f74a6401c855312f5219652590e710ca477435696f499cb1d6428e4b419682327c67292989683) (q (ReplayFast.packedGroup 6 0x6e47ee40db835e06b4776400d80020774006866d0026036c3ee846f2949036e0ee800d0026169433180db04161f3c2e4960d0fce47348e2956f010201fc1a7892529024ac2105c0db03ba00343d7801281b700040ee800d002616949818003083e1c2438b87010b725d242e380db16ea26ea06dc00103ba003400985a50006107c2dc97490b962c4c336865b07f21fec1538b5b06be0afa006c0010f3200342d280db0f4e1eac10587dd0f821f14b9e420b81b600343d587a70b4a569c916930300021e6470087cf19b630442e441b197d20e0206dc36f001b077437d80010f32003406d87dd0f821eb43d487c5027b02940548d2c81b700343ef40a9813e16b40c3400d81521f3c054868b00020ee41df81dd0f32036c98195a71c02172c2e48d2d09aa13cc4cc84e109da151c0848117022203845ec83030b0e360c22e800d102618a4ade89f681b70004054868b0b5a34b435885cd01871ea4bab400986060022054c00107720ef41df81dd0f320fe4135868f0fb21abc6968cdb0b5a4c0cad38187135a042408b81110d4602a42e3931f0a8e25f425280c30ff610ec14786df1b0603842c383031a261d9c2358629053e0fcc4db813d14da203c11887f901123aaa061d5a70d1e077435a82a712ca439c875858706064a9415c8a8081530fe434780010f321f643578cdb1a5a16b40c3811707720efc0ee96b70b8613cc1818a828027574c005d59f1b8900060ee8013000220141f8800b19a612dc5c3400b80020fc4402801303ba02a4a6080db0f26030c0d88691096e073c5d19515008e2ed43ee87c90f8a33bcb0d805d235612ec03d962b0572082c0aa8cc10016239c5ac41b18186036c3c980a900020fc400981dd187e073c3ee87ab0f8a5a72061c0db0f26000405494c100261a2c0618e01102e5a74b0d91ab2aee01f403d86e50f9e18ec2e48abb0b95030e345879307e220140ee917f096e02ec05c83e72d3a01ecaf1962b00521abc3598ce10406103419f8333018633ba06dc7df000202a4a6083f1100a004c0ee86c1096e073c5d187d90a1a16d42dd80470f2a16fc3578bb52382130c02e830f1f1a4ec45258ceb09760554af19541158e2dd45398cc11a4d02a600083f1100a004c0ee8ba502ea25d405487df0f4e287c3ee40a980020fc40ee801302ea25d44028ba501b61e9c3e780a92f1e1722054c0db002600041f881dd12ea1e9c0ba948911aa1f9c40292eb174a45fc09b96e70362087464b85cf1d2e1d64054421d810222044fa85bd150a1c920d8cc4f147a25cc0c58bdf1986127458840db80020fc40ee801312ea16d400083f103ba004c0ba948911aa1f9c4028b750fb216fc3928061952e06c469b8fde8003004c0ee821d00c200040118c5f1b3a36dc54a8e15039a0532000c0010fce036c3c9869305820be43ee87c90f8a1f04b0d812f18cd0be616080db0d261e4c00080610f9e38042e485cb2c3604dc09a808100f200bc08980b7116a1244a84850f126252548df42c181b61e4c0008061043a004c0ee89750f4e16cc09b96e700f21f043ee85c90b9638042b284910a1e13d43498793235a29da15dc029003e009c12e8a0e81b700043f38061043a004c0ee8c5f01b61f643ca950b16ea23040f7c5b503ba420c81d8e15029b05f455040db80c2087400981dd0b6a25d2000c21d00260774209821d002607740e7817500c2036c3c986931bca1e9c16087cf0f921f143e083371b96586c5da84bb0576130c25c950102e20964000814d0b860be4460950d03dd0be60ee83332bc20ca41d195fb006626e45ac841d089629d20a6c1dd029a23044e3837b16ee5b3c3628b58829b07743928e1319c1000606d8693043a004c0ee81cf02ea1e4c6f287a705821f3c3e487c50f820aec26184b902e212946e584bb066e2ed41359373061e4fcc454855528722b5c0a68c5b1ab233c400042bb83ba004c0ba81cf066e2ed4b4b80791672170c1bd88c105750b0606d821d002607740e781751bca1a4c3c980610fba17242e58e011b96586c0a090e70b6612e455d950902e25b142068555088a159cb1088c10665036e10e801303ba073c2da8061843a004c0ee82f90fce04dc09a94890c2e020403f814b005a14dc06d8003004632040078bed124a081c01e8c5f0582361470e8e291b02388c70594190a92374c03040db85f204d40898027005a04dc03c807f0c2e52243f38797043a004c0ee80db0cbe02dca85917f18be1f7c5ba87d90d5e573446085bf19161c945a08cc481b70be409a8537026e01fc30b87e70f2e087400981dd12ea168c06d87a72dce1f0421387dc81b7004c10e81dd12ea168c17c948911aa1f9c3cb87df16ea1f64ae685c10b7e036c226c8c10e490be610e801303ba0be4209c02318be2e1a17cc21d002607740e785a318de1e5c135950b082611342df87d90fba45fc3d386c12b9a10342278bb505f219a436886cd09762d7c5ac846b046a14742b485670e3e18940ab83751aaa25ea28ec9b70a3914fe49e92988a3b12ec5ac82350d8209ac6df8cfb12f50be60ee8013043a31bc22685bf0fb21f748bf844f176a1e5c0e785a32b9a103436087a70826542c2d0826b191605c45a684bb16be01ec03c95e302ae2b5c17c884b10560ccc46089c70ace15fc2348add12f50cce0ee8a3d06662a2a227d4a91739) (ReplayFast.packedGroup 6 0x384027809704be0fac3ec822b0b7e569c4dc425f819a0f1400040e1800203841f583c501990386066830500020fdc1a187df0fb208ac1b783bf083a1abc08f855101520c0c69683a5147a1b641aa947324220e32066c001019a542c187849d04561ebc1f5883701c222da115c305000202ac1fb87d90f8237f2066c001015613b41f587ad13621f741c5800109da0fac3d680ab13621f7418280cd2a5618ac0c440cd800213b41f587ad0f5e0c1406640e1906a318a066c587061e000405589b10fba0c6c0c484972d7217341d185ad115e1354358809d256a09a41918117014a0abc4db83bb01c25b14b25842f0dbe296c67c82c30ece209c181825f0e4a0334765822b0c7d10beb628abd2cb6292a1ddc587008e1b0437186dd09ca144406f86b50ece2f64217823508c235349b0438b87160e8a18dc11f0b560eec18d44ed860a0fdc00087d90f8221cc24ec5ab28a911be3a991ea889f15ac67a962c888b05ec0bc8bc488772aac91a8a9c884f1f5c2d9441d8ad2158c4394413985e3ad4515825512ee054450e901d1d1a4094139813a87e713ac28c43c58fae06221ddc6b10b890e8e2fb82c0867f0b8c19f42a18ce619c415085ae871719a433886610ec90d060c98eac867f08cc17b92c707150b0e338823b058607b45a7822085c7056c171420b8ab2082a182c1dd060a00041f780c10fb10c1600083ef0fb21f045ba8305069259b2182c00107de1f643ef86af0d1e02ac1f487c11ada0cfc14a967b0f2a0a340b788dd16ea542c170830506821c7c4608acf074634fc8f3838c8747542cb4b962b071b2a8c54082b913390cfe00083ef0fb202ac3e087df0d5e1a3c1f48d6d11ca0d245ba966c866f00042d08650860b0c7448042a18e1658b2109c7d70581030632880398b4216d2006c797238d0006000800d0072177432d87170cda198c06083cd078e084c81587732cea01f403d863b0dca56d2109c0390cda1c5c00080c1078e008c5ba40c1807219b438b800d0002030401187af025e0f3c3e480c10f5e00e40068023025e49f4001841f0cc61f742e58bbb191e02ec1f38863256104be001841f2a5659d431e40c187f200e438b80010fb21f243ef8cb106de00e400680010e2e32c43998003083e1c2433585dd0bc2024414f81b12bc64a948758d968073000401c80c128da03040978039001a000410984b703ba073c3d383252f2e0f348bf8deb0b9201a45024213800200e4b4a80c1842604bc00083ed001a1e643d487ad0f8a1f043e4961b235601e4af18799064a0a7c8fb80c0842700040978039001a0fb43cc87a90f5a1ebc3ee8d7503c2084c061893f116a0eec4d191bf0b91084e3cc80b92d3a084c1338e010a5e0b02109d69d2ef23802097c03900022dd45f840c38b9606342e64039801a00043cc812f007215c406187a7027b1f0405240c38002003409780390fba15c42d28edd1a0e1e647008dcb0dca1f3c3d385cb0b9202946a483c50b6500e6006812f1a0e0774000803901861f743d987052ba656d43e29737078e0e34a9587731a82239c8aa8d8f2e621bfa061c79907da54ac34887dd0f521f143e0813c807304bc00680010f321a2c3e78039018603f481586e30da20c145ea84c5067d030e09780c30d16574c3d9870503ba003400082132e6e55cc3b996750c0a082445b95e3114e17bc55b8b8d246a2dfa109c039025e030c3e7868b2ba61ecc0ee800d00021e64a8583c3173a0b0445a833f16be172c26291550c4e1a5c36688b71b1e084c3b986052bc64b0443f88a728e62c6c0ab83770bde355455b846d11722db4937885b2396367a109c1dd0d16574c6c78001001a1f3c19f915516be0fec3d986c1012205dc13580b3244e21941098d5510fe229ca39813906d217bc11a815708da0a843de892f104614fc0e681c2854308d44fe9298807304bc061868b2ba61ecc38286fd0d82077400680010f32542ca9588ff297e09ac9e4899b00fa01ec06e80fd2bc658ac1af812525820cdc0ab80310d5a1ac43668451104e21546aa88b728e614fc0e68038818704bc3e7800d000204bc1f68799077e54ac45a868b0582030c2e5412f8fbe0a84006809100022dd43ec86af07461dcc03c95e3025e0a7a1d1c68f23a64f2408e80a8871b1e64b3a88ff04b65342150c7df001a0fe41c680b300020ef404887d90d5e588c15093032b4e26e439b897c871b0034a5f80792bc600041dc83bd01221f6409787c107010cfe91984c90b5a172a109c09127e60494018802d2b3202a46cb40399f06418c78e906f0072084a19bc68f21ce25340168965014904be08b8802801b0004006812f0e2e19b433183cf079a07743c387e728c2101c19b87dd0fb2008c3d7927d17de17241a781372d624ac219bd27719e50be66678aa8843b38e4392420397ba1422097c21d0fce0be400082030fba1f04097829e85f3080cada421d840600340ee817508de2392101c00d0002080c3e787c917e1080e006821d03ba25d40ba80010fb21e9c17c8001001a0c941e6825b03ba05d4a4488d529fe17248bf813700fe080c41a892286672764a7a421d801a00040ee87d90f5e1a2c5be87a905f21e642e485cd0582126c10e42f99bce522a171c15102be3f9a160c5c924ca1732118cb9505c63f6a10ec9a300d620f2105c3530b21036e1c680db1e22))) (q (ReplayFast.packedGroup 6 0x5400080ab0f92030e93887d8817f005400080ab1ae231bc9958e012bfa4c0c4b384a7017e4acc4c68283135a58da05fc24326560f0c00a875f040902862f88a4481331cac4c5401785aa19d200ac1dd013200543ef87af0bba18d437f8e56802b02fc04c86630cda1c5c00080150046030c99c80171c5a03f45dc8cf906b60c241b4836d05c9005e1f587090cd619b438b812126561e1c1a4801701424fac9a4837f0f9e1032061c015013202fc0b087af0046000c20f86630cd61c5c32d80010f9e2ee406186e5099224444e180ba81871cccae483e718aa030a0b0c099017e00543d78120802b02fc04c866d0e2e000400a933902c20a54bcf89b306d228820b0c099002a4ce405f8003083e19ac336865b000204840b2801702c21fec26685b90b6e02844d981b1059905860b0801700a2000c20f866b0cda196c18382ff0b0607b426685b50b7206c406c80a083db1454a9485b9071d059609080510e2e1e1c1508cf906b616e40b28516802b02fc04c866d041607b439980150586074e00b80b10b6e1f642df9502836316f4a814015817e02640f68733000202ac0d8820b0e12198c38a866d0e2e1c3c32d832f16d2340c6a286e512221f645ba89250b8226cc1e78459296609ac14d92a51202350c00a825f043a28f46e18ddb1be2074c34f425f84be2ac46dd425f856e073459a41ed813219b4000825f03da0b0e5ba89b284bf026405f836f041704843998bb9173d06c6331865b041504865dc800a817f02fc3ef87af000204841a48099017e1f7c011800b025e2e7a090c001013202fc38495b523d502fe05f87cf0002097c1a480bf013219b4090824703621fec15082952f3e03f41fb8309081226ca150c003083e19ac32d84cd0b721e1a0d8c00b2f3e2e7a090c00104be0d241a380990e12198c33687170cb617742f08b7505421b9410b81b1254604844d994c106de002a090c003083e198c335866d0e1e196c153963b0c7a0dbc09042a181322dd438486630cda1c5c2ee85e105420f3c87582e103610a8604c825f16ea00041a483470cda196c1fb82a71a8a1c2438b85dd0bc22e7c87592a50361097e05f80990e1200043e78b7523d5085e037806d124907b6336865b054e0d443c340bf8132000c20f866b0cb6000405f81ed06921f6437187af0992323c00541ed8132520405fc0990006107c331866b0cb6177400087d900461ebc05f8349001607b495884c92c4201f405d41ed825e49f4384866b0e2a196c2ee85df07ce143c6f785c50ad605cc8c240bf800202643ec83eb0cc602fc95887090e2a1c5c8f58383081a0b64412823f164224942e684810ad502fe04c80010fb2008c1f587af2b9202fa065c0cb1b6a05446bb40cb829e056c6bf40bf8e1200048f581d50d82003c001803d0e121c5438b800107f6103490c8383055e085c72b820d05b2478c5f3846703da0d3c3d285cd0b9224cc6c284d50a26144493e9779010a044405f814b030a1fbc3f18087109a1ff406582f71a7907b60018e5708ce000420f8be7001e00f419795a108fa05b46c2808501fe280405f88f11c2a07b40e681d314fe54842ae41ed8bba313ca2b892d125223848b48ab51632242c58140e1a3c60dfa04cc1dd013103363ac87910ac647aa04cc30501321e4c9544099860a000406680e1009e530404c81ed0f821f2412f8b7d0f9e2ee418d425f81560fdc4d9831f136907b604c830501c2530406680010fb20fac3d68b7d06920d141a880010fba53043ec8b7d03da2ee4aa441ed977207b204cc0e1009e0c1400080990f821f2412f87af07ee21cc4e985b484bf000404c87c1019a0c1407094c111ca0d141a883490f920cbc5dc825f0f9e0c6a12fd4c111ca2ee41fb89b328be1984389841281330c1407094c1019a000405587d90fba1ebc3d68b7d009e17242e683a30936026415083a1293903860668305000202ac070825f063e0fac20e91e7237e2dd43ec885f07961f042df8267136a16d4227806f00da01a403588f911c9097e000831d060a0fdc16987cf0f92033400080e10f821f143d687af0156479c8df897d0ac6230451e831b102e20fcb0d9473235601e4b168acd04be0d1c161431b8f5e02ac1978b7d06920d44b16863708250b4e000830501c20fdc3d787ad0fba0b4c6ba80cd06aa0c6a12fcacd183208cc12f431b815607842e58e010636586c8df844713b50d56297822a8637172c700893f2d390b4e18283f70f5a0384066800116fa0d241a28351177200043ee954903db02ac20687d70eb237fcb1e85cb23e2014c1698a0e81c30334182800103da0fac5ba87d90f8221cc01c887307d60f2c330831f0fb2517c3ef86af01c235d4316969d0dca5bac26840e181560cbc472834906a22ee4070962c8587342412f822d20b5097e4db8d0911561152115d1832ef107b618283f70f5a1ebc066800101560cbc11587c50f821f243e781ed06920d445dc962d00f218dc685841283db0c141fb822b0f921f043e287ad0f5e033400080ab11ca205cb4e961b107e46ac69f806900f2132433a837b03da171c58684f513b6249c38d8539005a513c13441ed8efe298c4ed826903da0e1a115c30507ee1eb43d780cd00020cbc3ee85c90b9a126c35888af0b5e5a7429b8b7d06920d445dc813100d60e8420680e1ad62104a066c001019a) (q (ReplayFast.packedGroup 6 0x8c1cc84b681cb001cb02866d0cb625e407284bf2a2a16dc15286e32a7228d2072c7830cda1c5c0038979079a581403b839900061f9c62f8db71b023744a0c8e29035a2b62043c97901072e6c6e240778cda1c5c1e68d911b3a38541ee92fe800f077400340598cc6196cb79400780061774003800b1ca22e7c399805921d60d3c1568d6f1b8a362c7218d4f0a7a15240d98ac080b3001c0058b9f025e1ccc0018e5108ca1d6c20f866b06e258ec6a5810900b2151c6e28d8b1a9e56bc0d983aa80b3001c0058b9f025e000c20f80910cd6365c1b8861f01fa381403e8d4b2c76008c1358733136e003c7288465007a1c2433187170e1e17742f0870108322c846c280590f12395c87381ed14660bd415787db2cee1f2403b405981fa01ec01187170f064f8c92587d1120206042e24007800e012cb0693fd0f0d012e6a280232a29001e001803d083e1c24331866d0e2e178438080070b4a0dbc2d987d300461ebc3e684a5162653043b9902b0e66024403d80dd27c626dc4d282050f12336408481890b9617241e3931709aa151c1b38b1d0096019c536889d1aee36246c385cf0a0d001e38487150f0e18043d785b50b76001c55f85bf0b7a52cc02c8a6f278215ac53786010f0e07a43ed80b1016626540a18a1a80b31efc02c80e5008e000c23186010f0e00f4331866d0cb61e0c3ed86e5016a03f414a8247010e0c244d982af05920da404189b719421fc202ccd311a6a064469540078c021e1c2ee85df00b229bcb2d8007048719b438b87c9079e2402003c15700061efc23186010f0e17345908cb729824de4157826b0536340c0788ad7000600f4178959710960134003882b1c1e3754a878d6680b3090c30087830f0e000c20f87090cc619b438b85dd0bc2177c38080590fa217043e4824908ae52cc1e789b31c62340c170848307ea02ccb3b825f073e0ad449b42438c021e0c3c38003083e1c24331866d0e2e17742f085df0e0201643e885c10f92092422b94b3079e26cc68182e109060fd4059967704be252c1cf40598cc619b432d85cd0fb61b9402c8295136508760af815d1b69084e23c8df683fb02fc8c741ef8cc649dca4093168097012c0248d7a83db08d41168c831bc107a638b85e110ce133a0f3cd230342388a0d8ce191c4636045438e1c82cb008c05d413d83fa57fa06fc06f00d2148a063cd070f6503060008015018e005c05587950181031e8bd8015002e000405580c197721c7c1434099822e28c200bc0150002005c04c80c1018e0c7ca3540c7802e02640608001002a1abc3ca80df01fa031c5a681cf0d1a586cabb82911916357c2498751017e276c2a640df81321e5400b950b0182000400a87cf065e1f043e488c11c32037c2df81ee81bf0c3c226911521da40e47fd8ce1143a04fc88140c180020054060879501561f043e480a510e616ac0b040c181221e54055813d03090076ac88c4e8037006c838868120cd006e42a936100361a0400e40bf804201ac09840998132005405f87930f2e16d406140bf802e000406080bf018e196433482131c01031e07e805d1699030600b950b000202ac05f80c701be0c743eb80c0818f542c00080ab0b9217342d185a10d620cac06396c5256211d43ec868b0b62586c5a6807b0c7617ec22484c081bf1b3c063c0ff097e2d32061cdb11b8d026600b80990f32542c000831f015602fc76e85a50b9203062e585b3237e12e4b6240bf802a000405580c28133005c048801500024cac0c4818500421f5c5594017802a02643e786af0f2a005c05f89750b6a16ec2d185bf0d1a21b418788d50f92113204cc017002a02fc0ba80010fb202643c9831f079253fcb50836b2566031a04cc015017e000405587d912ea005c3c986d90da205d418e8dfb11aa026406081e702c903062d187d710da113204cc31d06d60d5c06085a30131030633a8283058a07a413496b12b7d005e00a80bf0002005c18f83c90f92005c05f801500020c7c05589750f3237ec46a83cd000202ac06085c90b9616cc6218a0481831f5c41a88b6802f005405f89750002005c3e780c0802f005405f8175002e037c0d887d90f26079e09f87590b9106c60008165aa92172206fc7c9002a02fc0ba87d90f260dac00080ab017e00543ec8793002e05d418e8dfb01330c7405585c90b9610343ac8dff237e0864021844e802f005c00a80bf066e25d200bc015017e25d42d1817500021f6434580df0132398409888d502d61e5c3eb80c706fa11340f380168133005405f8001015625d43cb8175064637ec46a812d005a037c3ec868b0b46080c3eb844d002e0d2c39e844d002a173439284eb00c2059404c8b0e82cb313c0c5827d17bd005e0d8837d278a1acc00b40df802a02fc0ba800102ca04c40b58e610fae02fc00a833300021f6434582030d820cbc1d180df0819059600a80bf12ea000405585a10f2e58dc0b28001064600541ab80bf01561e5c6fd80270fb21a2c3eb82c1002a080c19986c100020cbc9e180df855e0b5c06f833e82cb00549e2840c817f059405f87cf06dd041e9588107131e5b120d8d1eb018e0df43ab9764817f059405f80150b4a000405581612656172408f948a82cb00040558015018635c405f8cf708dd05860c494bd23dd02fe05f811102c226342d28e01129a1a2c34685b882c3) (ReplayFast.packedGroup 6 0x2c02004c0070bba00249f380828013012c00987af010e001cae485dd0c6a1f3c07285a524e6041c0048121195a4732083c0070bba18d4331866b02d6092c08385ca81cb012c00987af027a021e01180070bba12dc004816b2c4201f4a55401383ba004a041d2590c75017e336865b0552000c01e841f04ee020c0d681ed16064a640268e468027012c00386630cb6004c187882f0b6a16fc1a987d48027196c3318087000e08ac0e987df0dca202c06586c100b2012c009951506de04f2009c003007a09ac6d28141231e023c07280130a164a64ae1805e83a7021c115804b0cda196cb0282a50362074ca8a866d0cb60a94001841f06de32620e9c04b0cc6196c37281d30213463c08441b18cda196c1528003083e06c20e9c00719d2338c6544109962616e2043c0072b9208ac025866d0e2e17845ba83c7010e042443388c706ae36dc5eb81ee821308ac0038b7500961c2438b81d31b49021e38b866d078e042400780070bba18d43608003007a175c32d96052c420a9423a88c71b3636dc6fc8e1d010e2f5c6e88e1f081e313c6288c4903162f1c11685e525aa4e0c9bb93608457012c003866d16ea25e4121822b06de26ca115c00716ea012c336865b0456463c15342438e121c54387870106a2348403f8cfe8457001c384866d0e2e196c1e783f506a20a9c0e9c1d3070108a6a9286e48247001c3ef404b83ba08a4003871700960d64000404b800e08a438b804b0046048c121404b845608a41b7866d0e2e0f3400386630cb61f7c372804b0552231c5c3422b800e08ac92c93e7124908ae00382290e2e1784115802310ce090e1ae8000845708a41b786008453001c00a4227800e177466480070bba332a10ec247256d084e38b83570006107c7128e171cae37749278c8483fb19b432d82a70bda2c0a0f9c003007a37146e68e1683df2e146288c4923262c020f6c27104ea343a090c71700fe04820f4c003083e19ac32d8f7283cf08a41138df683ab1b7c3ed41b19b5e0bbc5778b02835b000c68b8dd10bc638a20d5c06f00d2146a0c0c96313dd050e0eb8db301d23432097c7d12a7104b62d28003083e19ac32d836f0b66008c589956d0ee5048e2f094a08213075c6e080f11b65032e22d8002810f36dc0ae8e228107084c23c822d1b9d016610e8b1f1b85004e02680471a8d003e001846308ca3922003c1dd000e01640438013010e01640078007009658d40414087800e01640b6800f08fa00942c5405f81c634d202cc00f00b258343008edd1c4a37140cf8d6e80b3001c007847d004a01646b9800b01fe1c5c5cf91b306b6150a02cc0590f0e35ac00396170e121c5c3c2838080b3012c007c00700b2003c01296350106001c007802500b258d409e816d026e161438b85e10f0a0d5c865807b040a008c05985ba802758d409e400f800e1e1402c9503001e522402f80130279017e0038059001e5224001841f0cd6196c26695030f0a35745cc8013a4e637d408485cc801f001c3c280592a06032c2ee85df27123614007816d0006107c0098cd90eb600f438b85e100be0cbcb1a81311ac6009ca55826b010e0d5c57680e50a161fbc94c885d10660e4c48d40e59bf236640ca8db2810f008ca8186630cb602d437281090fb501660038003083e1c5c3c2808700b20094300835901ca18f4247812e81cb1c2438b87010b4a4cac1b79303137637946fa80bc810f000c20f866b0cb658340058787099a039202cc0070006107c33580590122021c02c85a50b921f341b740598e2a180402c80230f5e1f3411585c880b3180400387850026090c2e68df5196e530402c87da810f358c6cb405fa912001a009c781000d002638b85e100461ebc375400783ba001c38b805f03fa021c53780090026048c2dc8b13084612f4ac28121848a0482091c7170bc2008c3e988672b0a04861ab91cc8027044438b85e1002602fc0988357010201fc4338281249500260438a6f000e017c00484232b0a531a004c08714de001c655805f03fa49cc0888003083e19ac336865b099a039409880812b0a0a043e982a707ee0d0c0908663242207bc00440e58f5e16e2043c00700be0e648e2407783ce370a02fc08700be2e6409e87af14de16d42dd8b130c72108c04585c10fb5017e0438a6f000e017c5dc8dc500ee32ac5cd4077801e000c2ee85df1ca237146d48ddd1c2e362c232822f070a04340d6881305f6551c2a3965b1c85017e0438a6f000e1c5c2f0805f00461ebc4338357096d017e0438a6f01ca001c3ad805f0cda1c5c1e6860900ee048c1ab81f3025a05e45e89787179104b670c94191545048e00187e718be36dc7118d812832119408681ad152a06c423a8bec80bf021c537805f01cb12fc259405f814603940438007177216d402f81098f9211ba02fca6f0e121c543ed86310c662fb42b585cd1642017c09680f281cb0f44384808714de001c09187150cda1c5c2ee85df0fce0fd41e783fb0f9245bc0ea863101ca24a43dd81090ad611442788ca1102104263de86a90f761d0c940864e81cb1f9440c81ab11724fe497f4087800e000c20f866b0cda1c5c32d85dd02d6581404380e5027a22841a487af07f24d9c6de82a7004e0fec3e4916f03aa28d417f8307099a034c65088110f7624a43f28a99155a0f6c5524087810e001a072c00701ca))))) (q (q (q (ReplayFast.packedGroup 6 0x531215bc00312f90ad6001896a855b000c3eb40a78006029a152c00310d90a860018a18853b000c312429980061532148c00321ed0a160018a0e8503000c923427d80065b9a13bc0032d7909c6001976284bf000c66d424b80065d52124c0032385091e001974e8487000c1b5422d8006278a115c0032a1108a600196da844f000cae6421780064912109c0032c4504fe001813e8417000c45a4209800621ca0fec0032c3507e6001962683ef000cb1440a5800602920f9c0032c5907be001963683db000c8f441e98006542a0f3c00329cd075e001865083a7000ca8041bb8006522a0d8c0030781026e001809a835b000c4cf41a3800647c20cdc00323ed062e001921682e7000c8f341658006474a0acc0030ce90536001871a8287271c47581ba827b07dc19e413b81560c7c459412d920e1d8a091c48711f613ec444889109b90486373921e8217000c3cb8a5c821305d4b1d8ba2820f1114080c14d152103f653f83e5155903ee18e8382803300b400c40e58d36301451640e18d320cc2065c0030f3902861bb946f0819023e6038afc810f000c1b9408380065d5a03bc0032aa9019e55683e31515018e14c968e80bf10045e0405987ae0ec202bc3d90d85011e3548284804715dcbd6401d84b61342007c14f001d0026385800880371b8444c40138b6225fa008c0530539003e0da813a8017054c00840098a6e181a003cda7039d000e00580030012198c32d80071cae55a4114800b2ad2048c00585e100464f9ca6d8205001d001e001800b00264c32001c0090016000c20f801d0c7a001c03180091cae000c20f86110c7a1294728800b0cd6196c2ee85df1ade006c29e8159177637bc72186e300ce015c0479416800f000c20f80090c7a001cae4401d8012002c001805f1cae011c43c8d25003a12a40318e4a808f002472b80031ca2002c0038d6f003614f402c80471a4a12a472581030dc6469cae09639002a3692023c0091cae39440018d6f0a7a01640ac801b000e1194005803d28fe03ec5d6963b004649f46d48d4f008e01dc37191a71c0a015cae0823519aa32fc0cc890928a501de00580fb0012198c32d85e10dca469c5768c8f0425017e004800b0026017c9f28d6e80bf002402f8d25000e068c00a8e2480bf001c2ee86350e1e002c3318d3a803b002400594bb1b52576c0038003083e066c712897906a257049278c928017002c035806f000e164c03b400f8012000c20f924f03f9002e0048dc503ae003c0038003083e0c3cb1593f30a8e0074042847d0c7a002a00ec0030012007472b8467007a052c0b6817302ce35bc70b8d8b021608dc536400b800e0024b158dc5001658d4041401d800e2842007c003083e002402f8611094a001c2ee800f003a56c46e28e5103ae05744058e4300ce14f46b7918f0107002400380151735019e0048003044e240c37182351c09017e007805f0012001c2ee800f003a56c4728880b00061c2438a80670ade14f491a84251ade5dc466e40678006002400385dd001e0074ad88dc51ca2202c721840f009a05740eb8467007a089c3718e05046a019c443886f0856020c2a394530c1a10fa041c00f0012001c2ee801d2b62202c65a820b176d017e00480070bba0074ad88dc51ca2202c721804d02ba075c0018467007a1c2438a805f00b2184c52386e30a7a48d42b58e051ade221411a87e71bba0cbcb0281f2801f003c0048e56801f00240038003083e003cae4863c801f001cae48007001256c463c800f0bba000c2ef8dc51ca2392c0eb815d0952349404380832cb611d441285470c1e58846f981e70fe5021e0098164810700240018007189e062c6e28e5102ba390c2548d250e121c540418cb30afa15ac458873310fa1ff46d4811903f21354a598d4e8107001c627818b0012331c0018cc3095234943908bb70e6649f49a08cbc80ef2afc003821700aa014c02880090bba395c6f98e43176e028202fc0070bba184c64892e11929016600385dd18f5002e0048b9f297e002a00dc0070bba18d400480031ca2395c6b7853d044d002600d800900d2469c90c401b8036008c0048069003e46ac0048007002a04f4025c5a52605006e00380090e121c5c5ba92c48027001c43140098012004c08085028027012c004800700261c5c000801b06ae11ec01187fa8037012c004801b00464e8a00dc01b0097012c0098009000e1c5c0008059004611ec1ab816b2f1604f4096800880b3001c000804b00260024384866d0e2e17742f08109027a2bb407e835702d61f7c5ba8bb9070e3a1ca55404b8026012c004401b80360022025c0070e2e1784000960d15da0d7200dc0070ff5004e3d7800902461b8c3d78009002607a4003866d2f3e0b0a009c009052a07a2004c1dd0026012c00487af0046001c2f0808315c6202ca8a80cb0286021c36080e100b2017c8f1820918620cbc02c8143000600f420f813d00ee49cc90d868100364fc471440e1800600f4b028d9b036209dc28581ad03da581c580408780461ebca8a80070e121c5cada80872c0a0382043c0070bba06c413b81ad0dfe2892041c04b002600243d78023000e020c417816d2c6a01f4a55813c8107008c32d86630dca001c33685dd2b6a020cb2b86ff1c123724b008b6e8107196c33186e5000e17740d886ff1c1238a4b008de104e2) (q (ReplayFast.packedGroup 6 0x13c028806d00de076c02a80530496012c29084e909c2037c2e0818b030e0c340c08ae080970154029806b00d2076c010801f009e014405b91ab017e230498185ab009603ec09987c1041102fe3e48052816f014c3e4805504b6014c3cc806b00d2076c010801f009e014446093b30152012c09980fb1b2e187c3e282d480a701a4037801700a64c0c2d281e10a4213a4213806b0042076c00f8055042646ac0a04053802e27bc035806903b6013c02880170fb61f7439880bf15c212a402a8053016e31b43628d050ed61e0c1928382817f01ac03481db009e014446080550f32005c010806d06260c445b196a1059e04cc02e8b7c816f015400b806900de148427484e101be062c34882cd12c501560d5806b00d2076c02780510042007c0c288c1002e1f248b78055016e123a02ac021003e0614035806903b6013c02888c10f92005c0d5916f0366015405f41b380d601a40ed804f00a206e40d98195141902fe00b95b480ab01ac03481db009e0144010801f030a23043e48017035645bc247806b00d2076c02780510042007c0c288c10f9206ac00b806d00de23e4263805515c239546eb87da80ab008400f818500a201ac03481db009e23043e482e7081a0144035806903b6008400f8185009e06ac00b806f29de31b403688f911821f248b7845700aa014c22d8d1528de173405e8e3f108616c46a980bf038a11bc2f88b58838b289c4d78915144506ae035806903b6013c0288021003e06140684141826203ee010801f11ca0614027805111ca35c41dc8302802f20c4010801f01f6061c028801701f616b42d28797028206ac0e2832b00aa1f8425986c103c2253c23384f70e821a842e684770ada210a0e2c1ab00aa014400b87e101f616b42d28797028205dc2598021003e013c52c8a0b0e8206145518c4305920c0c50b85cd1306018c0e2874b108603140cf80a71dc106ae252879701f616942d6814103b20cac02a8051002e1f842598021003e06140d5894f042e1d0435093cb12690cae07d84b30042007c0278051060606140f083c306d505062598a0281f7014400b8141064a01ac034802101f604cc19583cd1bd605d2195c1410e9a11d4035802101f604cc029832500a20e0c0278455096607643cd83d1076e0fe4347894319460cac4d38129147d0cae4f386a10e8212cc0ec87eb0f0a273c42183a2828307643cd8141074e129c19543a7828212cc0ec879b009e0144460840d074e0fda0a0c0510282005a195c45509660764035806900da01bc4ab894f1276255435083dd065624dc1d3942912690cae30c89488283115407d806b004204cc00f81cf02ea05045da806f00d201b447c83a7065612cc0ec804f13560f745d184b512ae253c49c8621126d12d6027805108ae2a1426b8a16896701ac034805103b61f4400b44a9839a275a0d9c053009e01440dc8fc703663bea0dcc053009e01440dc44a781f60fd20ecc1d913f5124e3578158891f04c40ba41d98fa601a403581d9018112062d2830288f70fb41e64479962a174223bd1970f6d06e67ec8f0d0372402a1d3c25705fe1acc98a424b88120e9c53d824a88eb0c94962446f94e213fc52c446792a2310c4a2445b8e9232ba07dc05300a21d341cc80fa88af015402780511af1115602a80530d5a238a229c6852e765442228c69d2d85113e08e8d65030911363d587ad1ae1112e05589db029907ae0f5837a87b71a9c06283da8893095c17f93c529664a8a11bc233046e1b22021c1fd008506ae0d581e0888f2f1c2cf8c52887f0facafe869327665a8498181b088670fb44e4834a885f00241a5413d87b20c5c09e421f83ba030210dc40b0f15077e3ac928b043e077c35c821b04c6112c25a8a09028e513a215c46929f5109e034806f0a460782211d62b004a358a0dfc1bf004a19021f2c7b107c9107623a8d950bfe114a20bc4eb0585104e01584171b2d0aee34782ba876705f453c84ab0de21be491e937f0caa19341d9440f82fa56921cfc0152249018e06883b91ff901761cf805d00c50f9e22e84a910e210ca1f2c5a5067e1d1c1f1c74b0b910f6e26e88951a650d66053835887af154402d43cf8e960a72145c40107ae11dc1458917125245b21e3c31d0531042e2d0810a878b1b440ac43c184ba215a198c239293d0a9e3a680ab0662546a056ca0903d602b415341658d1e05921dfd16316750eee3a68c8c801b08cc9f083908007000c00643b180061072066c00301990eae00184268577000c15d416f800605ba1d1c0030745005e0018016874b000c63a40c1800603021d0c0031a590176001805c873f000c6e54393800623721c7c0031ae90e3600193628717000c5fb43878006296a1c2c00314b90e06001862686f7000c489437380061ba21b8c0030db50db6001881686d7000c1d2435d80061bd21abc0030da50d560018790869f000cab5434b80062d5a1a3c00325690b1600182c4867f000c70d4337800637f2198c00306f50c8e00196968637000c68f430980065a7204ac003012905c60018170860b000c6b4418f8006063a17dc0031ad90bde0018b4a8237000c08d42f580062182178c00314ad0bbe00187ec85cb000c38f42e18006136a163c003058d0b5600184c485a7000c27942cd80061cb2164c003166d0a0e00182828587000c26942c18006) (ReplayFast.packedGroup 6 0x67c7b2421b89fa31420d9c1b3116e1f4462641b3843616fc61d867903660a9a1d3c39901990a9e2e18c0e8437300462840df8f2a102c10d9583054d010602082190d7a1d4c202946122c60984192879907f202ac0eb858f01be02948ea922d004218dc58b4121923e24b409088ee85ef14bc172856a827f1dbc09f42bd8d760a0213fc3ef0d260e9c21381b1842606c213bc2ff04ae51da137c78f04fd08de2948b50841f1cc42d98b62841b083c41d8682837708340dd87cf185506ee112820d07d61f4c0558c1d037648f449784ab07f6591c8f781412ca64a120ddca9d183a089410680ab183e1f4ca1085250de205ec4f2859b0c9a1edc49787e90ba606ec41a420d841a3092112c20d184a1f4c000420d81c20fb4b7680e10d260fb436086ed015a16ca0e8c8bf125a488c2cc40e19842038460f418398b22bea070c0e1183a1b0457d8c2b0306236447487cd184e5ebc11b89e92e5e07420c1c7cd153a243c3608c272f5e1c8491f8c1b0b3a13fc245898881c3307460f80e103062bec3058c23183a1a6c33b85d9153a0894496888d108a23a41068bf90a0212244f096bf04de12ba112ca9d285e0894597420d8d221d24304869b0f262254474820d05d21b1459782610d724e4c43a8159086e2d74605420d8d221a6c3c984511816124443a86b7059a093c1068b2f08060af20c1c67704ee23dc479887b22a623bc5f2833b0e720fec0c142998f260fac18f8298830708dc0c18c1a84ef1a6ca9a86c92e4a2fe43488afb18160ba424882cd165d09b624882cc846f2beca1b8b7e81c31a6c61397a30c3a24b4474953517f21a4425286770bb21a6c3c6873b2f461c8430e8cbb111e24b44948ba70ae615ec2bc841f11b223844749237046e17a436396cb0a7613dc28295c501c209b4242848d099a2ecca608a1314522aec51c426d8cae165c136852d12d22eca124c1170ef506ce4b68c1e830b05ecad24105972e2faa056c1852be61b04252804504ee1a4c3c980010b961734398874d0b621dfc297818d079e236c05281b313d60d1c17b9671128e538408280ac830b1b042528045089e172c13b840d0d261e4c2d8849500025ad412486ed100e1cc43a680a51462251c21181850b99113e36083ed089e1cc43ee444f894a011446d85ca84ef1e4c1f782770fba113c3a6839928462ee417781ed2b061e7a1c5cbb9014e04dc09a856b01024dd213bc7570f2602ac1f7831d089e09dc3ee8bb905de068c0f9813f05320dccb888ab907065bac01985f907150ca61978000830b12543bf852f1bde021c2b54045808a06141948c5288af1034a234329955e1e4c11581dd0d8207343ee874d08ae10340fd832908ce0f4464d44678e621e4c46d907d191a06240cc44578e9a1cc4248879304561a4c1f6825b064a0f341a588db02ee569c292945500d202c463882ab28c647b412081ed003e4d54ab6841f188e166445e88a317222d446154185808a12443c9822b0d8206143ee832507da096c1e681772be61b0434987930e621d3446d80a5030e02c463882ab28c647b412081ed003e113cab6841f069614941fd87ff17ca307449588a316a22e0a0c2c0450f2608ac2fa840d087e0614194c74d12bd06160ee874d0e621b043c983290b62192c3bf930f016206ac0a68537030a2b3a194c1dd0e9a1cc43c9818906523234677819911720f5470a4199a02606647bd43298e9a1cc43c987af191a06245674323814a28c2146c8c123aa0b020b7c6bf119501162fa874d0e622ffc26a86c10d261e4c22b85b329a6293c5b1827d031207744728c8f2c760a3414d845b0d7e500ca3788bb2c7a05bc191837700962b3403e842301a20ca46848e3323b6011222dc40d087e2b3a22bcbf90bea2ffc604845716f604a43978ad50b7a2fea22bc79329a616841c2445584b25aaa227d3550fb9012e025940285cf23a4446867b095e1b2c05182e7283d112e034842e887f07ec9698aae886717242e585672d8910be3ac8354825b14a439d9235231a1c8c9478a8d08f226f44e0812c884f19a43e391ee87bb102421e43c3a8661be420093fa87831abc0b243a98f9a00021d3c0ab087d059e234846d2279046e0b3811a872f096c1f69570872b54c49aa432b855a1732189c1a326cd05760ae9452802f005c2274311802e112a0efc01703bd0c3600b842e8603005c21942f7802e0f02056c0170159006e00b801a85ab005c5844071802e01c2167c0170a2d0a8600b8300850b005c2c1424b802e5962116c0171bb1078600b82f683b7005c3dc4075802e01d20ecc01709cd071600b8a1a8373005c44541b3802e0a820d8c0170a8906b600b82848357005c5044183802e0ea20c0c0170abd050600b8a048277005c4ff40fb802e060a004c0170011037e00b822c817f005c4ed40b7802e225a042c017139901be00b89c880db005c4df406b802e26ea034c0171371015600b81b080a7005c4d64051802e26a2027c0170359012e00b89988067005c4cb4021802e00ca00fc0170109007600b87950f921f04104868d13a6007c9d987cf01561abc00e91ef00960f2a00ec017041202ac00e85b5082a14e40cd8397072a145c010807d0861012e1d080a50835007e00b82090d5e1e5400f813a803b16d400e40219bd653e200fc53304be061a00bc943002e01ac0348021003e))) (q (ReplayFast.packedGroup 6 0x4c5548a91153a16c43e98047125619149968a81153609c449940479556235cbc691b7154e1834552401395462a74360817d155e1a6c0238a9f0e86200419d8aad125a24ac3488841114622b48cd843700d62a8424a85b10dda0f4441c8ad3151613dca69801314fe028c6f28251150231948748a9a80d72a7c5578595020e1082023c17d155e1a6c5488a9d03a22a2c397831702be2a84294806b0bb604843778aa7155a02b453f867d04a60f4c13780471536495c540415f82fa1b040b3815f1559059e54e817d03a21b0434885b102ce1bb20e8c1d1055a2a820e8caaf0d362a442ca852902422ab40838a7903a216641fd80e711d248f4056892f14fe4a0433e81de82431a6c33c812129d24e6c47483fb01ce1d040efc1df154d05f654e817d048a2ab45f5891724be16fc5508529257e08ea122ca9d02fa16fc5508aa30f9a2aac11ed1950477170c54d417d95222a8c54f805b0ade08ec12281dd02fa2a842d8823d29a638420bec56f15221654207817d031222f480d88a310722a2c3e683ef155649ac81c424584762a8c54f856f00b62a4453f83d9047a041c0c488de847b16c43e6839e84772a8c54f8aad17d627b454d891724be170455081072b49088e11187cf155d088e54d8aa3153a1da43e98aaa843b247449593a0838f2abc5568aa30bce4eac55481c70181083644f88a322a624749d041f9955e2ab42f38aa883eb5c9cad3824a83d75c441af41e5848a1e6410481ea837f16ec03841af8d1a13320ccc7950925022607482b9109202220c9c43d041105ae108892922d212ac91e83c282cf02b41f8415f8f361f6a0a9c2c50615053e206930e826702ac0f7828681370364358809a82571e5c17b4123811e30ca08cc69d0245044e0cc8cee817f09e405f410d8d4635c2080c98d068d03de381844e81df1c1415340e78f6a10fa021c25f0085035e22f816681ab1e4c43a40c98546272a05fd4b501ad01ae3c7831880cb1a3426440498e061c64385806b0792169ca2a403d800a36ac6a881dd1b8e06bc3cb8799020100de05f831106e601a2007c41108250016002800f03d21e643cb8106801f00146d581e8800b38d495d803d1c6a2ee47eb8e8d203a25d4032832f06a20d248129033019200140778c2f04e6003c82082d92676412411780e7029e012401b8dab2a4211a482580d5014d03be16591fe800b032401e8e3512ea01941a4903306a24094117832f203a36ac5dc8fd71d1a13ac82480052096029c06a902f01ee08ec16587571751035611780e7029e012401b82732a42003c22e846b2082411482782d90ab61072064c03d1c6a25d4032834920660d44812832f1d1a40746d58bb91fae053c02490290192412c05380d501de13ac82440ef81de116422e8463208a410c2ad84112c4a044a077c22f01ce00dca9040d583ca3f5c117901d01ce053c02480ef2092035422e8463208a410c2ad939081df36ac23e82c281933f5c814822f1d1a4074073814f009200dc00280ef20924cec15781f50fee1f8c22c80c881df0794117846901ab08344a982af23fe40ba002ce8d203a039c7eb84d5000a13c482240659c6a10a403240c99b560b0a032ce35026a00f403290431c6a00bc09b80810861019601e812720924074032904b0b9e38d474680e717723f5c0648c3501a9032626a84f1208a15241f34065807a25d46d58e35014e1db400a403d9c6a11dc4ba897908ee1aac4ba8e3501de0054086812b0a8e11dc4ba801500ca03bc75a80c9101a057c71a86ab1772119c0248ba102d6054c2b5887f1bce14bc2278351017a020423784d5026608bc23a8119007a21f42158e9e82d713c42b080bd0b5e46b40dc807903f104ae23b8975002a019407780c9101a38d43558bb908ce04340f6808100f246b4095854908fe054a095ceb50256054409985ae82a31f242e44133882a10c2095cba108ea132c01e888317f5043620b808103d903be23b897500ca1c2c00a87cb0e9617342e484ef0b5d032623b86ab1c6a05b4053840508ee38d415a80650d56029c37e808708ce3ad406485470f962eba064cba112ea06fc23a84cb0d56029c01e88830aae2fea01ec463007a0544086804912ea03bc0648a3710260d04099812a82a7425c0c98ec6822b01e40f9411382da54ba032ce35177204540898e3508ee1aac12a8467021a087440681530446019475a8971102a21741c8875b002901960b58349047a0192111c6ab044604cc75a816b06920196032890507190876089811508ee1aac71a80a70eda08741a48dac843b044c08a84771c6a1aac23388fd043a30bc75a8a1d065e522210ec23b0596435414b8290826708bc119846f11da30ba08ace35257625d2089ce35257638d4089897506923ad41a8846f045e0cbc5dc82550846119a089ce350fce044c0b5837c822738d43f384770d5604cc08a8113043a0df41a795e2843b38d40898115004e11dc35589750fce035406986bf06fa0d3c10e94612c7e0b7223bd2bb1c690d061a0906288eb424c0c98ec488df416c0c98eaa88cf39f40c98fe8889f1c2c0f94423821a054495e415b82b6540a0b1c1632a0d0ca6239858a82b710bc3f340ed8466056c07691fb148207663ad83288037006c0ec89f1045655f2202c47d18e6162a1a2c0a32d0e445a153c70d068a0e320ccc199032a) (q (ReplayFast.packedGroup 6 0x1bc0d3874d0b9a126c0e582d5039e0fec3d682cd02a659ec0918183279a37a20c1c1831849072e0ee849d066e031c6b841a78e621e4c64695d30e162eaa037c7af0e6201ba022cb630b4a0e5a004c7d3047a3134125800907be2c04180823d0fa6313400483df160202b4107824a801308f43e98c4d0496314c34d89d113aa004c0ec8009187605ec0dd872f0252504c29493a7117a230c37988a310a6207411b854110a20cf40d38465045e072c9654009847a1f4c626824b0e62020c0048c1f047a314c6259281125a238442088d9185a1f4c626824b061a2cd46258c49291a09ec5a4927b160201146074009847a1f4c626824b18a61a6c39887930e92094c61687430f6e24b44958841183e149c12a8315029a002459a8c4904f62c045b185a7072d0956629878d14763122129c23d0fa6313412582518e62020a125cc53065e004c6768bc7062e05e41d64245887a01da11ec32f075108ee15e8c0c844b08945bf83d5178108d65e1917d15f9088e1568c40843b0f8c64642118026073461d4057a5e6015a106c27f0fb907e60bd935b2b49077e3ac829c83a31af490841c79712071c21a86c5221606d47fb41c79fda06d486f41958606004a0c8c31f144105f63e081f282cf084cad381e082bf001478e415d8eda1e141ac4141a9a6073c469897481d303a413a8b4280871afc021413d8a324262096c6cd0daa056207ec1dd00e103b6a2a83cc81cf1e640d682670041038e05586dd2f5101be037807681ab05b4038406b8872312a02bc67909161a744f984ff08a25e4426e84d90ba2175411a80e308c2057200ec3250311004e02380570fa201ac553801d155a004c54c8a9d155e186c9c2406b95460074556801315322a74552842500d6114c54d406b80ae011c0098aa50c5e2a8c54e801d155a2a64a1d8809153d011e551801d155a004c54c8a9d15522fac48f888d00d615bc54f8aa527b220b4023406b953a00745568aa315522fac49087e900262a6428085d080af2a8c54e801d155a1c9c0098a990876015c9c78a9a80af015c03585c3153d01ae02b8013153200745568aab27de245c92f93310b822a8202bc013153200745568aab153a1c9c55781c70e7629a454f939b008f2a6c2de8aa080471d3413e401d954607740098a99153a007402b8aaf00d6019c554802315560ab4023406b80ae2abc0ee801315322a7454f8ad11552019e3e980c080af007403385bf00ad019e0098a99153a2a842d994270f9e534c5488aa90fea29fa02bc01d00262a6454f8067154216cca1387cf29a62a44554805714fd019e54e8a9f0ade07740098a990b822a6c11184f91552146402d90992286169482381952241007600087cd00021cc454e8a8b025207743c98aaf008e019c54f874b04fa0072033c001151604a43978ad50fa62aa2023c01315322a7455087d3155230f4552401d80262a642de8a9b044613e428c8fbd0b4a1ebc5da4013953a2a8c0098047092a007455780670d2216c45788a8b0e5e04a400087310fa62aa456a886b153e59a41e74067954600745578aad153a1c9c023849500261e640338a9b0b7a2a7c293856f03f21d0c287820d043a12c4456841f0a965d2421b81e92d89019e551801d155e2ab40238013153a13542e6852f00d6084c0338be11549019e3538aad0e4e250449e891f123a245c474885322a64a043db8aa70de61ce4356820915522a2c033867909fe5e9c228885114be15d4076406b808e004c00e84d50b9a07742978aaf0d4e2ab454e872714fe03f49ff8589122e1ce48a9820924aa2a2c1fc832507f604a419686431962194c2b88c6e803b011c24a801315462a742e08a9b00d62ab42df8a9f13da2aa4357801d02ca2a2c53f9173123a228c41c406b8026011c34885b10f9a2bc4000404780262a74023806b01aa08ec54e8013008e01ac06a8aa125e648f449080e7155a2fac3e88aa881cf2a74009804700d61f3406acaa10b962abc29480d5155a4e6c3a08aa725221f6a06acaaf0e62039c3a08aa702820352073c69104da1f4c5548a81155e4a3c47788f3125248dc2cc8177072e29fc4f48609287637b2035c047153a2a842948aa3002612944a0893d155610ec391806b155e1cec5468479251e147c483876319ae4a7a035caab154608f4554801d0001011e54e8aa11546004c54f856f008e2aa40358aab061e0ffc54d85c9057a1f7cada87c10d2209b41858ccf21f61ebc0248209000101ae55485c90c462a6c5518aa1153e15bc29482bd14fe19f43e68aad0e4e2fac9b68ccd15d1011e54e8a9f1542011c3e98aad0e4e45743e88aae808f2a8c5508a9f153a15bc29480131556011c54d84910d62059453f85c9003a1f3c55683e126da1a1c59e81911c41011e54f873f15462a842b792f3168e22f491e8aa7125e30dc557874f2771004e0098aa9008e1f4410f404780262aa454e8aaf008e01ac556812d154214a49cd935727761d044948aab154e084497780e6825b2ab45578a910c3254fc540891d04e2214c1568a7f151604f4552406b955e2aa403587d302430ab4000406b95461294550852915522a4408383b30b32039c91e892f25022a9c3e99257025a2aaa023ca9d15462a7c557874300262aa42e48047155a1c9c10e81c7115a466c21b8aa50fc219fc70c8aa70d421dc2023caaf0e86) (ReplayFast.packedGroup 6 0x74187869300921e4c00080c10156534c3ee820d0f821f140c788d5097205c41e34027916e20d400ec0290092007401380290e0a1a4c02480370f66017c1cb80330b6500de0ee806700be1ebc1f680270202077401487190e1a1c143c9827d00962df40568de5052a00dc042840d010e0d34063408581622b3a02fc0270751012e02485fd203900a601380010f9a00a4299804b00ab1e4c042404b804e0002014c0270052017c04e804b00a902c645d843e80ab01242d9810103ba0154845404b80920274014805f081a031c2e58793044e1acc17f82570096086405840c784ae01242d986930dda00dca0186bf009658f410c828f016313bc16f409d8052017c0138032810b1cc43a5814c80bf096c23d40338f2600dc1158032806f01242e5403382020774024843f020e115a014c69300921e4c0bb81892b4e52f40c3825f07da4f24048898507f60aac1208759024a05345b186d10a4a16cc056934b13022b92013c69300921e4c05594d307de009c18e805f0fba1d2c014814d0b660bc42998531006e01a40198085058e10b40b082c528c607b49aa405f863a0fbca6980ab0d2601243c9827f0ea20adc0c480290a6614c401b80690b660bc4042842d00660b1a013c09d0d260fbc02f845529a61e4c015802704ba021415586d1050600cc1d5409d87de017c34984550f26112a02fc793085e00de1f794d300921e4c38585330a6200a401080b10b6500c612e8259089500a60188029006d012602487930026031c0778121027a050459c851900be02740ee81cd0b9a426c2d0814280bf017c024812101de1e4c2e6852f02871d2c1aa405f818e01240a08b39027a004c004805f17162f9449787e9253905063e980ee827b03bc3e9804900be004c063812118a6303c3538bff090e00245c28b39189a04f4580869307de49541ed892d05ce2cd209ec04900be004c06380ef0242314c6078bff0e6246444449153233254648be8c2d01062f1a090c7cd01df22dc0ee80c700260124090830f106a07340608b390279031e06382ad0281031e2d88141015603bc45b81dd018e1254348801300920c3c41a85cd0f921f043e282fb0302050a0a0c00101df031c2d8877f0d2221ac02484950f9a201c0ee87d30e62017c3c985cd0b560f3c3a58025023a27ac0fa8ab901de4c3c1aa8153179d031e2d8869100922bc400087cd04a2173202fc05f018e053c02a40c78f9a0054063405f818e00541fd805e818f0fec0638395018e02ac0a085a50b56075c938414183ba031c05588db028216840eb814f80920caa063c0010092031c8bf87d30a32077424c80238e621e4c011412392ea073c5648c3e818f169400081dd0e62031cae98c6e8203002445c409d80122e42024c09d0f5e0122070c1dd00dd012602481dd0b8201ba024c0490f261cc43e983bb013a16940248bb90b82126c0709403072e1034a8d40e18e6a0122065c79305dd01260ee85c1009201be06087dc8093012404e86bf0936500c0ee85b10f2631bc3d583088093170404e804900de1032024c74d0e6207743c98049087e044c1918986809301241a5409d8b82004c2de800903ba0384a6980cb0202027400485bd002603840ee80cb29a60734091814f203a057c0bc81bd279a2f0a0a7cc1b15f624345e04123839a2f4c0bc901c813b00242de801301c2077406594d301561e4c2d58101039a048c61c8c2b0ade427c187876d05de0272091c1cd29a61e4c091823510d21fa42e983851069048e0e694d30246100448693cd15f5048e3c98bc10ade0e144c94101985a2f1c629890d160103865c28b91170200043e98b8b067624bc3f4854f16fd032e533879307d60c7c0ae807080bf10f41a540558012004c5c8840116e1011605593b300aa5a82004c32f00020cbc11e87d300260024022805f019607340ee87310f2617243a58c1d04fa256a065c1cd03ba1cc43c9817b203a17243a580a5030e51e404880cb043a35c2065c18907720cfc2b18302812f1e4c348967109d2097a02fc0450012004c3e9823d0f5e025c6238c6b00be09ac1ef80ca812f08f402285cb0012004c3e98097020216cc3d587af01c104069a58bcd288205aa070c32f002605ec11e80ad01960f7c402822504da2dac2018ae6819705ec0e681dd202227e40708188812f0cbc11e80450b921d2c3d78013001207340ee87d30e621e4c62085b3015a307413e8aff02520f7c7bc405f8026311c6358b0b149202b46044045865e004c00481cd0e6208f43c98045012e032c3d787ab0b9a1d3413e849b0b62077411e8793265631bc6f2805f081a1afca01830880bf004c08989df0252017c61540cb812e0114197823d0e9a1f4c39887930b9a323424d81dd013a073c1f8940308b502763bf81dd0f26125c0528021146202746b887ad045210fc0a74097865e1f4c39887930e96323419787310fa601143a581230b7a077404b818d167214645664097865e08f439887d3001201143a583cf024616f43bf852f002607340ee8793014a005c51884a1012e35c43d683f1004a04040a9930f060610fc172837501960b6c17e828f0036251c59c8b9282a71d2c3988793081a021c1b08b290ad61a9499a412383ba1e4c3d7827d2656048a022c32f00121cc411e80830089048e2d885bd0945011600981cd03ba1f4c3988793008a)))) (q (q (ReplayFast.packedGroup 6 0x214551808b18be229c2d185a102b20a941a78327005606ac131843f00cd00ae0158095012e173422096c4812b0a1415082688127002403987d10f2e1de43c29497010a022c62f80950ef21e143e886d10db202140459497073a1e5c3b7802701260d940d5809d093e0a9204ed497104207ec2d282a100e2025e221812a81271e5c3bc8785069e077c2d3807081170c9403b9171079214d40ed4085a92e1e5c1b081ef03be16840384073801201443e887790f0a1e0c525808518be022c009809306ce0d8420681df0d660e0416f80f500e5024e3c287790fa202143cb876f012603d404ac2e500c1024e1ce8797051a4a8c21f884f05ea0d941e7408b8f0a1de43e880510f06292c042876f0f2e02949b381dd146231ba042c32500ee020c1e685a701f901f6235846d119d019e8898d7d2229014600480670dc61f443cb876f0ef21e143c1839b00a203fc07c851300fa0f3c095852f01060d8c1b08c5f25f20b6c8fa843f1a42032203ec06700a2040c1ce839b059e1f443c2807380e201b600485ba80cf1de43b787d10f0a11c409580090f0a01f404087db0a2a00240f181be807700241b74019801202d414a80931365002e1cc800b00320a1c14487d10d1e0e8a00cc00900160d443e881ff04020e643a6868f063a02ac5dc8383007607cc00c86710f2e01f41838d63055216d405b8070807700240b6800f0f1216ec2da827114c1006618e874d07322ee41c1800b06a207fc100868f015607cc0e2801f0cca19c4bd4806706a61f84a6f400f82d20352005c00907321d3418e80ab06b6006407187890fa2075431786310016596c20c802f0ce21e5ca3b81310b6a01e4007400b801200641cc874d01561e2436686330c5e1f440ea80e300e60c741ad868f17720e0c8ef947700160e140f681a302b201e468d841a801700245dc87970b6a26847228e071bbe39341d78dab1ca6363401d80f1001500661cc831d06b61d340b683290fc201b40988bb9003101b61cc831d06b605b43a680a70cca1a3c1a9858a80cf11cca894063aa52138c09383f300c6098c3cb836a80c754a427584e3024e0fcc2e582630dae066202fc559023501565dc80d0809700241fc404980c60c0a021c00907a20c949b788cc803b3c740218189003a0c0c031819f03423b845938e5e803b2ee400e40439e3a03447858bb918b900f64c6803c806f037406c8f8c804f1b4436c825e80470014068401d96c2161a00bcc450013008c00b8009003a01242d996508047002400b83eb015601243c986910046109c013803704be47bc3e18094806f009c00e801700120fac1328958804f002400b80230d2251c45784023802e009c3ee834b002e008c132801700120fac38582990f260c7c178801d0409008e0048017063e0fac011804901d9008e0048017063e02ac1f5802300da007402495fd12b1008e0138e02802f07740248189002e008c01b804b0086009c00e8637001202ac3c9817c8097009c3ee4037802e008c01b80438012009c00e817501d65e6a01bc01d004e005c31b80090f2603dc1b84023802a008c013801700121ebc47292b914a1008e00b801500120dc400e80270c6e00240558793089d005e00480ab004e00740248793002e008c3ee80370f5e30bcb3d83490196010ca3980ff06da13a42e2808b2669010e00b80370f5e59ec00e8c2f29822ee45708aa2806f005c00e8203298212ec5dc8ae10025008e00b8023040612ec00480ab0f261f043e281150095008e3e68014802f005c01380490bfa313401195bb2039008e0138049179a17f400e8027160a0f640138c4d0f5e56ec80840178092041c00b801d0092010c01b8c150422008c80840378026007401b801d039a40743d7901107b22bec2948a4328662c1c3e68b0a8087004c0518049178e2f1470a8a49203a2ef42618bc1202a504cb9a88c30a7a069200bc01d0092005c70a82110026073401bcb0107b230042234017802e012408380238f5e407200bc049020e39fc80880230f9a1d6c13a8013002e05d400e804900120cbc3c985c90e9607b409f814b066603a45798b0b080605aa011c049020e39fc8088275002e009c00e8049020e1f746008b0714862bea00bc01d0092305457a4009800200240ee801700462df200bc3a90092569c0c4800903ba0404013801d0f2600042e585c90e621d2c0528187006e01541c495d3002e35c412f804309d20c2c56282f92e024d2c50a8c8706690156ae980370092000439887930b921d2c05281870b96062400481dd004e007400b8d710e8a097c021878309d20c2c4148877158a1b149a582f8806f012400087310f2617243a580a5030e172c0c481dd0202009419b87af1bce025c0dd82d11189005e00481dd089900260138049001248b40488017030e047c1d487dd00aa1722004c037003a5304013879300120db41d487dd0e62017c05c80770092172c2e484910ac213d202fc0090096009c1d487dd0e6207743c981fd015e1eb43d58122809700743c980bb23561a440fe40098cd200dca308027009600dc0ee801d064a0f343d784b72cf60024b80404b806e00740139688806f0774080801d009220141f88189020e4042013c7d3043d0076013801d00921722013c7cd004d00ce1e282a8804f009c0249411000100a60298a4d0265009e00a81dd004e) (q (ReplayFast.packedGroup 6 0x2924009401b8012006c00c879908121af402683d101f20bf418d8da1235a004c0ee8049007e045c054403f8812014a004c01b007e1024027804d01760a5c004403f807e006c00c8017008e170454491ed29e25374a31830b0ea616ac10491cd00c61f240264063852a01b46c1401b880e006c029c11d002500fe3a987c90326022200dc40702ee00643a98047009a0f44036801b01b22bdca95811f03ba00fc35d85c10b86061ca3c8b17011e1ad407a8012807f01343a9801b01b2047c21e947901be027200dc0bb0032004c0ee804d00da0f4400b8799008e1f1401f801b03d20e4c02485ad16c100fe3a98799066e029421e9479007d006e0ee804d07d2006403695d3003617040978b391b05006e02683e92ba600643ba801303ba01b40238017003600fe06f8b3516662924595401b8026011c03194791a22045c64480fd0d8a360a00cc7530f32025420486bd04c2024c026801b0032037c01f947903d2029408f80ab01b20d7c44d4019812a006c0238409009a043c05d87530032014c06c804b0732547a029c09500360774204804d0176024c35e8799057a079c9a7966303c2014c08b83e50329006e13086bd0812517c065869500e9006604a8799003602ec3ba8409009a006404986bd0ea60cdc05280b503c2012c1d380b0816b1024b3140b1823e00ec6ab84ca812b02c409380b1002e02d404a8047165e04142df8b30816b005c04e86bb0502077418580d1016e004c06380c902f602d2068c09d0d760a0418581dd0162004c0e680d118c202bc83740d1813a005c5739491122e497c0c285c3166102d6806803b20dd02c600b8b34813b025400b8b33008e19e400b8b2d12da2cba04ac0170169024e3a98409048e0f7406c804dadda458ca36801701760e5406e803b0c862c8cb4d8b2e802f005c157830b009a556a044c40700af0c94068404d880e005c157830b0176015c14b87530f321f141d080a905c2013202bc017055e5bb4185404d8492029200bc1dd080e01340958799017603fc00b80572dda011c1748aff055e03245b780131772259c06e817b15d604c492e85c315f1015e19685bf0292540c2c696ed00f21dcc63740178f3202ec07f805f008e004c3ad87c5055e0f4400b85c10b7e10f4a8188eb00ae084c0978adf0112303c5ed809c8113055c17582ed018a3d2479b8f190722073442d89d517fe185408c40578ea6036200bc3d1008e004c05d875b02720bac17482af002e2dbc064895d12c22bfc51680d7122e224c46488f524be015c57c85c3030a2bf200bc3d100264ecc00b81b3170a02c461d8c2d0e5219e40fc4017a766004c0448095002e27e40494089802628b449087e901124a74b4c84ff04762ff2044ca2d1242206c48b881f00260734524817b0352070404481c28263011c0648679011d0136009804d118200ec181404d808e04ac05d82ed055e1e64026811d864a016e1e4800501a10136a9487c50eb64d942e084f10b8651e402d811d023e044417089b706f650b40e3807d0bd600ec026931c8257004c09587c903ba08c401d80fc82571f243e281dd0f322ee405d80ff057e04ac09896ed23c6037419c88b920d104c619280d1022e02a43cc8bb90096059c52983930d6904ae3cc83a7056104a6ad38206824f073400941258ed6079200cd79f0031038e1cc80e281bf10240e840978fa2037a023cc25008e025c0928bcd024e31040bf9413247a2484a9f4127824e30cc0928bcd012e24542df8c6a824b049c6198097024a04a45829399044504a609583e9077d049662695bb03ba2e2c094934b024904ae04b812b188204c4609896f18ad04c60958c41012e4d5c494942f18d64f6460182bd27322c12095c127186616fc0284127989a56ec04b8c4d0ade174c46487e517c2315a092cf832ba61f9c0114123ab4e2392090c7610019046e33993bc822b2d945068c9c820f1d3407040d981b202e207cc00901750366104804a80ab1e843d186e7273d007618e9051050e414406c400581f202bc0ee80050046015400e8a65159e0ec40a840f98156077400a8077002a1e64385843d0b4216a41db802306d207dc3c487c901f1040e36080ba82031acc17f8257278a0a4c11595f881af48dc3f28646809b01344ea89c5227d01f6565807d01ae451207fc77905c903f68378ff3036a43d2047c08f01923184a9d95a481f304b402840f780a2002c07040f597720c0a015c399005501062d481b88013002402040f18012086a01cc009007103be0048d4481db002462f40eb801245d2074c0090641037600488cc81b3002448040d580120d0a068c0091961032e00483ca8193002499440c780124bfa05dc0090fbd02e600483f6816f00245b340b580122cfa058c00918a102be00485b4815b00245f940a380122f4204ec009182d025e0048c68812b00245c74093801230a2033c0090b6d00ae3bc809300561f24122402b80ce1de4049802b0ede02541da829d0b9902563bc82450125019e00480930056170403387da812700241fa802a811700241fa4085874a51da033c21707f100ae03387790ede1e5c189802b03ba01ce0e783231ae1019e0ee85a100561de40048c5f0f2e07bc16085a500c2004a028c0090fb500ae0048779005604ec3ed402b8012024c03986d90da20e7402887d10f2e1dbc3bc8785292e) (ReplayFast.packedGroup 6 0xcc06085a50b4200ac24a879709ee04041c2800100ee0c943ba802d001a0f3492d817504b655dc08f400d83ba00cc06085a50b4200ac27b8797092a0024080802d02ae0e1400080770eea03fc3ad804d0026129406c83b704d604ac05b8133025e00dc0298547001a159c1bb81451596215400f84c300fa021401a8581039a00bc960809a805f0acc6808d5525d24c1a00fc13f090602cc14d801e801b00dc0ab875b009a004c2b580bf01b60034570402d870a000419280ff00860134009815b03da04d41c1808100fe01e4017802d013610c41108115027e014c1db81d280670144004c009008a019a004c03300ce00240008071002900ce03380330b4216ac38587030b8200243cb87c903ba01cc4ba950300b900ce019806680fb06741f28c62808b0024022407b80c6006405080b080e30024035c7470f2a1f243e2804109be0e5418280b880d3171c3ca80bd074d004600487470f2a0004055839903ae0c741eb85c30f92547ca4f9565072a066c11f8bb9017203a46b0809700220882019c1d70065007e126801e80cf0774032c0950181018606e811480af015c000403d80ce00f2022c2ad000100ce00480008053000c013c00900a1000e0138799009e025401483bd000648b4ad38033008a045c07385ca808b01842e440338eee041a001c029004e025412d810f000600942e64003805201140ee83b900261204027825b006601d400140338b4a009c01481dd00561e6412d810f077a02542e685630ace15a42d6837b0256009c02283e904d62d7c03e80f9077a2ee40ab83b90eb60dfc0f58d1d1c5e281c8fd806a805300cc0328117030e16b401381dd0f3201945dc8033022e061c015806902ae096c087809512ce03249b280130eb609ac08c812d0266014c0478e3f04722d7c42a85eb005231f42e685a500d7055c2b3807d25324382014cb5f001a01ac0788c0f166a0314014406b8b4a51ca034d5f50eee020a032c033004e02543cc80650eda1ddc0528187010601a2019c04f04b61e6404f8091006501a612d804f025d01960138095009e096c0978027012a096c3cc8069016a172c3a58799092a14bc08c85a50ad645540324069804e0254027825b2d2601a4015852f024a1e7a034d5fd00c3009c3a5825b0f32172c098810500d25192022c3b907d2013c12d879903d2011404d8fef26ca01ec09d810f0251011609c835f01a100a67998f2d1e76048479f402781c2004c013825b0012050c0448407009e0774054811700760a7caf180610605009e01383e90206013c9d7804501c1009e081804f2d421e640478027026606c412d83e923de5a843cc95a7005101860a0879905a64c6202ec01329662a3c46040598f920142000c1dd0002263402c81e901da02640458013031216947fe4059800206240458c6f2ba6000202ac189131a1c0c38585a700e500060458000808f005400987070e221e5c2fb85cb004a15ac2788d2e800307740768013000201843f381750226031c8088db9037a07a478940018002004c0ee80ed0fce04543e4840d05ae0b64a4480e100a2031c0808db9026e090c03c8383235a04b4b81400183ba03b400981cf02ea031c6dc81e90f920454206805100c60ddc023812700ba046c000813c802f16bc0e782b500e100063cb81e9002603b408a87e7039e2e8c2d085a301de01b400084c7018e40440358179037a015405180590f6a03942068087070e018c3ba801680ab015405640c78026073402a80c680b3004c04581cd03ba01643e4806ba0221e5c009907d00c206f43f38f1303d231ba02cc1dd0116004c0e6901102f22f4a02ac055002633b45e3817901d6035c3e480d7116e1704676808b012a07740098bc702f206cc3e281090b4a5ae402c877d068a2a3c75b40598cf20ff45c28c2d181e2cd446880592ea2247c127865500d5042606b8ced01161f1445b80950cf207740098bc702f206cc3ca901100c240d445c9503036e01640e78c6f0212093c0e940eb8312022c0ee82112021035e06b8013178e0a2c62940d780262dcc48a8bb080ab03ac676801302f6085402a81b301ae22e470a8c2d0e5214aa06bc5950312004c0bd80d681d7004c0e68595031205ec07680d78116077480840558026035cb01923d124203b402a40d781ae2de4075801317ea27e45f140d7972203ac009817b0e52468c37b86490be5015606b892900a9041e0b985c882031d4c08340098d820022023c101008d0526224804680cb019402341438782011a013c027008d002e0058046806700cc0234085810a011a096c12d008d039e073804682830664023413f835e011a071c0e3008d026e04d8046827b10cc023413ba8ee011a09cc277008d04ce0b2804682630aec023412f8746011a095c3a5008d03060608046824f0e3c023411f9496011a08ed2a3008d04661b58046821f0d74023410586ae011a07fc2c9008d03f60e2804681f31f8402340f5a78a011a06fc1ad008d0346b3c8046819724cc02340c9ae52011a05dc227008d02de10b8046816b082c02340b1a54a011a028c6c100a102763178046812b1f4402340938dbe011a047c6d1008d01d6367804680c71acc02340538d5a011a027c68f008d01363468046807f18cc023401b8c62011a00cc2ff008d005e37280468013006c0048019002e011c59a8b2b1666))) (q (ReplayFast.packedGroup 5 0x32c2e685470eee448c001800903ba00140058d712a561294b3a94c1000e2d7c007935501ba1d6c0aa88a70b024492004c0050016003c9aa80010006037400681dd002605d40e780892ae25454a60979700a219cc5da8115001204f2002c00b0006005405c804b000a03545354005800a004a005c00d0006004c005804b01720d441a48191002255941dc800480230054005c00b001f077408180c0801700345dc800a801b0c9418e80008017002c00681dd002602bc011400d8e9a077400180130f2e07b403c800d28da518492d801701a60182006c003095a0002005c003131a044400581350b560e12005c1110312569c4ac81348007002c00180290001000e006800b131a000c1c2400d801a0382001c00b00520774006800b0006062402a82ad0b4e003ca63400d8016000c3a996ed00360002005c003001651b400081dd00ca040c02c83948017000cb4a800300160004206839501c1002e00194610002002c028840b072a040a005d4610002095c001801901ea018c00581492bf2102c1bc85cb00821e5c05d400b8016018c00180f500325184000832f04ae0abc1358013021e003408e946f06ce0de4143801d01b62b84119844505e6212c42c91cb05c607246c980a6801b095c0878003009e0b4c05781dd0185002e00180f528c2003400594b2801b0064452807a8017095c087804f0006058c00682d280070054001800b0052007a005c001001603dc0358010803f0fa412d80890b92014408785cc803726340c485ab06a9000e00d8001004e077400d8001012a096c192808d0e9a004c016852f021e000c01d806d0012168c02d818b00a60e2c00f8075032d007e0128013052a52cc25f84c318da05142b3836906ee0dec00f40038036000404a802d0a5e023401080030055008629781dd0002004c1dc85af0942127c01183fb00021f9c0a38377021a008414d81f0805b0774027800104b60c9404683d1002602bc2e5810505a601243f3814701be048cb31829b06ee08b200dc02500260fa4156802f2e2206240ee8011012a038c049809d003600fc2e580311b4202d4023802d028a03cc07e813b019e337c198403187d20ab40c48025002202542e597110036038c0ee8013006210340118377028a05bc07e4031855a0e64aa4949f019a051401e8a7d01663342008c051002201a2017c671006100b633786651a5e13d200bc74d0f2e0ab402083850072005a006c0af0185002600481dd00de00342d281dd00121e5c08580012912004c016804b01ba05d4a60805f022900b6028825b0d2a04bc0129570801b077401980c10b4216943cb800d00570e1402b400d83ba) (q (ReplayFast.packedGroup 1 0x4013800f0016001404a800903ba000c01d8d712a56001c06585ca800f000c00481dd000a002c00793550002025401d8d712cea54ac06e874d01f6) (ReplayFast.packedGroup 0 0x2c002800f26aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40549 : (runProg 6 (evenMask 217) (s40549,get4 s40549 0) p40549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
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
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R Z7261 u46 46),(R u1 Z4 1)⟩,⟨Z901,(R (R Z4467 u32 32) u96 96),Z901,Z901⟩,⟨Z1569,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1569,Z1569⟩,⟨Z2658,Z6470,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z172 68),Z3645,Z7448,(R u68 Z172 68)⟩,⟨Z1102,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1102,Z1102⟩,⟨(R u68 Z1864 68),(R Z5674 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z6766,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3837,Z7691,(R u68 Z377 68)⟩,⟨Z1215,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1215,Z1215⟩,⟨Z2044,(R Z5861 u114 114),Z2044,Z2044⟩,⟨(R u121 Z2932 121),Z6922,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,Z4212,Z644,Z644⟩,⟨(R u91 Z1390 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2267,Z6194,Z2267,Z2267⟩,⟨(R u128 Z3095 128),Z7077,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3462,Z7309,(R u65 Z25 65)⟩,⟨Z966,Z4542,Z966,Z966⟩,⟨Z1720,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z1720,Z1720⟩,⟨Z2679,Z6549,Z2679,Z2679⟩⟩,⟨⟨Z225,Z3708,Z7481,Z225⟩,⟨Z1122,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1122,Z1122⟩,⟨(R u117 Z1917 117),(R Z5719 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z6791,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,Z3878,Z7754,Z436⟩,⟨(R u121 Z1270 121),Z5191,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u112 112),Z6006,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2948 57),Z6952,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4302,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1436,(R Z5381 u106 106),Z1436,Z1436⟩,⟨(R u111 Z2322 111),Z6262,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7123,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,(R Z7366 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4598 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1792,(R (R Z5628 u32 32) u96 96),Z1792,Z1792⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z290,Z3739,(R Z7527 u46 46),Z290⟩,⟨Z1155,(R (R Z5012 u79 79) u106 106),Z1155,Z1155⟩,⟨Z1966,(R Z5766 u106 106),Z1966,Z1966⟩,⟨Z2859,(R Z6852 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4071 u32 32) u79 79) u96 96),Z7825,(R Z518 u27 27)⟩,⟨Z1315,(R (R Z5246 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2159 u46 46),Z6062,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3010 57),Z7004,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z727 u47 47),(R (R Z4427 u32 32) u96 96),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨Z1485,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1485,Z1485⟩,⟨(R u111 Z2441 111),Z6326,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7165,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3589,Z7417,(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R Z4668 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R (R Z5644 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6732,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3789,(R Z7639 u46 46),(R u4 Z339 4)⟩,⟨Z1179,(R (R Z5045 u79 79) u114 114),Z1179,Z1179⟩,⟨(R u111 Z2005 111),Z5807,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2904,(R Z6897 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4139 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1368 91),Z5281,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2226 111),Z6126,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3072,Z7057,Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4449 u32 32) u96 96),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1518,(R Z5548 u106 106),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6394,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3319,Z7193,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z7288 u46 46),(R u1 Z12 1)⟩,⟨(R Z915 u114 114),Z4480,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1594,(R (R Z5597 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2666,Z6486,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3671,Z7456,(R u1 Z176 1)⟩,⟨Z1107,(R Z4938 u79 79),Z1107,Z1107⟩,⟨(R u53 Z1879 53),Z5679,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z6773,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3859,Z7699,Z387⟩,⟨(R Z1229 u96 96),(R (R Z5125 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2053,Z5962,Z2053,Z2053⟩,⟨(R u121 Z2936 121),Z6927,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4239,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1394,(R (R Z5347 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u112 112),Z6214,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3102,Z7084,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7328 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4555 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1735,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1735,Z1735⟩,⟨Z2690,Z6562,Z2690,Z2690⟩⟩,⟨⟨(R u14 Z248 14),Z3716,Z7501,(R u14 Z248 14)⟩,⟨Z1126,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1126,Z1126⟩,⟨Z1937,(R Z5740 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z6800,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3882,(R Z7783 u46 46),(R u14 Z459 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5231,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2089 57),Z6022,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z6965,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z4370 u32 32) u96 96),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1458,(R (R Z5397 u112 112) u114 114),Z1458,Z1458⟩,⟨(R u111 Z2332 111),(R Z6278 u46 46),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u128 Z3197 128),Z7131,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3546,(R Z7384 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4626 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),Z1803,Z1803⟩,⟨(R u53 Z2725 53),Z6654,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3759,Z7567,Z303⟩,⟨Z1160,(R (R Z5016 u79 79) u106 106),Z1160,Z1160⟩,⟨Z1971,(R (R Z5774 u106 106) u114 114),Z1971,Z1971⟩,⟨(R Z2881 u64 64),(R Z6870 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4084 u79 79) u106 106),(R Z7844 u46 46),(R Z541 u79 79)⟩,⟨Z1326,(R Z5252 u114 114),Z1326,Z1326⟩,⟨Z2198,Z6077,Z2198,Z2198⟩,⟨(R u121 Z3027 121),Z7022,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z759 14),(R (R Z4434 u32 32) u96 96),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1496,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1496,Z1496⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u112 112),Z6342,(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7176,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3595,Z7424,(R u68 Z160 68)⟩,⟨Z1070,(R Z4676 u114 114),Z1070,Z1070⟩,⟨(R u4 Z1836 4),(R (R Z5648 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6736,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3799,Z7645,(R u4 Z346 4)⟩,⟨Z1186,(R Z5067 u114 114),Z1186,Z1186⟩,⟨(R u111 Z2011 111),(R (R Z5817 u112 112) u114 114),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2916 57),Z6904,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4151 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1373 91),(R Z5294 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2234 111),Z6145,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3076,Z7062,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4453 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1531,(R Z5559 u112 112),Z1531,Z1531⟩,⟨Z2582,Z6418,Z2582,Z2582⟩,⟨Z3337,(R Z7198 u46 46),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,Z7297,(R u1 Z16 1)⟩,⟨Z940,Z4510,Z940,Z940⟩,⟨(R u65 Z1689 65),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z6509,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z206 65),Z3680,Z7463,(R u65 Z206 65)⟩,⟨Z1114,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1114,Z1114⟩,⟨(R u117 Z1900 117),(R Z5694 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z6780,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3863,Z7733,(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R (R Z5150 u106 106) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2062,Z5978,Z2062,Z2062⟩,⟨(R u121 Z2940 121),Z6935,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4263 u32 32) u96 96),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5351 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2293 u112 112),Z6234,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7090,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3496,Z7343,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R Z4564 u106 106) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5620 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2709,Z6582,Z2709,Z2709⟩⟩,⟨⟨Z264,Z3725,Z7512,Z264⟩,⟨Z1130,(R Z4991 u79 79),Z1130,Z1130⟩,⟨(R Z1949 u46 46),(R Z5753 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2835 117),(R Z6825 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3886,Z7801,(R (R Z488 u78 78) u106 106)⟩,⟨Z1290,(R (R Z5238 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u121 Z2123 121),Z6038,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2973 121),(R Z6978 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z708,(R Z4382 u106 106),Z708,Z708⟩,⟨Z1472,(R Z5402 u112 112),Z1472,Z1472⟩,⟨Z2382,Z6298,Z2382,Z2382⟩,⟨Z3203,(R Z7141 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,Z7398,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z4638,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1814,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R Z6674 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z323,Z3763,Z7586,Z323⟩,⟨Z1165,(R Z5026 u79 79),Z1165,Z1165⟩,⟨Z1975,(R Z5780 u106 106),Z1975,Z1975⟩,⟨(R u128 Z2894 128),Z6884,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4108 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,Z5264,Z1331,Z1331⟩,⟨(R u111 Z2216 111),(R Z6088 u46 46),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3037 121),Z7037,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z767,(R (R (R Z4441 u32 32) u96 96) u112 112),Z767,Z767⟩,⟨Z1500,(R (R Z5519 u32 32) u96 96),Z1500,Z1500⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6362,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u128 Z3295 128),Z7181,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3620,Z7432,(R u68 Z164 68)⟩,⟨Z1087,Z4696,Z1087,Z1087⟩,⟨(R u68 Z1851 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),Z6740,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3823,Z7650,(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),Z5087,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2021 111),(R (R Z5838 u112 112) u114 114),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2921 57),Z6908,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4170,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1377 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2245,Z6162,Z2245,Z2245⟩,⟨Z3086,Z7068,Z3086,Z3086⟩⟩,⟨⟨Z859,(R (R Z4457 u32 32) u96 96),Z859,Z859⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5568 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2623,Z6430,Z2623,Z2623⟩,⟨Z3353,Z7229,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7301,(R u65 Z21 65)⟩,⟨(R u91 Z954 91),(R Z4530 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1700 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z6526,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),Z3691,Z7474,(R u65 Z213 65)⟩,⟨Z1118,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1118,Z1118⟩,⟨(R u117 Z1909 117),(R Z5708 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),Z6784,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3874,Z7739,(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R Z5173 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2077 u112 112),Z5992,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2944 121),Z6940,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4290 u114 114),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u91 Z1424 91),(R Z5373 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6246,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7108,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3503,Z7357,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4571 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,(R (R Z5624 u32 32) u96 96),Z1782,Z1782⟩,⟨(R Z2715 u114 114),Z6610,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3733,Z7520,(R Z279 u78 78)⟩,⟨Z1137,(R (R Z5002 u79 79) u106 106),Z1137,Z1137⟩,⟨Z1959,(R Z5757 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z6842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,(R Z4060 u79 79),Z7810,Z493⟩,⟨Z1305,(R (R Z5242 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z6046,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2999,Z6992,Z2999,Z2999⟩⟩,⟨⟨Z716,Z4410,Z716,Z716⟩,⟨Z1476,Z5412,Z1476,Z1476⟩,⟨(R (R Z2399 u78 78) u106 106),Z6312,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3233 u64 64),Z7150,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3583,Z7405,(R u4 Z148 4)⟩,⟨(R u117 Z1056 117),(R Z4656 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6716,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3780,(R Z7619 u46 46),(R Z332 u79 79)⟩,⟨Z1172,(R (R (R Z5036 u79 79) u112 112) u114 114),Z1172,Z1172⟩,⟨(R Z1998 u47 47),(R Z5802 u114 114),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u128 Z2900 128),Z6891,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4120 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,(R (R Z5270 u106 106) u112 112),Z1337,Z1337⟩,⟨(R u111 Z2222 111),Z6110,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7049 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z4445 u32 32) u96 96) u114 114),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1508 14),Z5538,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6378,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7189,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3639,(R Z7440 u46 46),(R u68 Z168 68)⟩,⟨Z1097,Z4720,Z1097,Z1097⟩,⟨(R u68 Z1859 68),(R (R Z5665 u106 106) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z6746,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3829,(R Z7674 u46 46),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R (R Z5116 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2032,(R Z5844 u112 112),Z2032,Z2032⟩,⟨(R u57 Z2928 57),Z6917,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4186,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1385 91),Z5339,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2259,Z6176,Z2259,Z2259⟩,⟨(R u128 Z3091 128),Z7072,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z885,(R (R Z4462 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2646,Z6454,Z2646,Z2646⟩,⟨Z3373,Z7248,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7274 u46 46),(R u1 Z5 1)⟩,⟨Z911,(R (R Z4468 u32 32) u96 96),Z911,Z911⟩,⟨Z1573,(R (R Z5594 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2660,Z6474,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z3647,(R Z7449 u46 46),(R u68 Z173 68)⟩,⟨Z1103,(R (R Z4927 u79 79) u106 106),Z1103,Z1103⟩,⟨Z1865,Z5675,Z1865,Z1865⟩,⟨(R u53 Z2760 53),Z6767,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3840,Z7692,(R u68 Z378 68)⟩,⟨Z1218,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1218,Z1218⟩,⟨Z2045,Z5866,Z2045,Z2045⟩,⟨(R u121 Z2933 121),Z6923,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,(R Z4228 u112 112),Z645,Z645⟩,⟨(R u91 Z1391 91),(R (R Z5344 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2268,Z6202,Z2268,Z2268⟩,⟨(R u128 Z3096 128),(R Z7078 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,Z7315,(R u65 Z26 65)⟩,⟨Z970,Z4548,Z970,Z970⟩,⟨Z1726,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨Z2680,Z6550,Z2680,Z2680⟩⟩,⟨⟨Z228,Z3710,(R Z7484 u46 46),Z228⟩,⟨Z1123,(R (R (R (R Z4984 u32 32) u79 79) u96 96) u112 112),Z1123,Z1123⟩,⟨Z1919,Z5720,Z1919,Z1919⟩,⟨(R u53 Z2818 53),Z6794,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z3879,(R Z7755 u46 46),Z440⟩,⟨(R u121 Z1271 121),(R (R Z5195 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u112 112),Z6010,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2949 57),Z6960,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4306,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1446 u96 96),(R Z5384 u114 114),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2323 111),Z6266,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7124 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,(R Z7373 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z4602,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1793,(R (R Z5629 u32 32) u96 96),Z1793,Z1793⟩,⟨(R u53 Z2722 53),(R Z6638 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z291,Z3741,Z7529,Z291⟩,⟨Z1156,(R (R Z5013 u79 79) u106 106),Z1156,Z1156⟩,⟨Z1968,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1968,Z1968⟩,⟨Z2869,Z6858,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z522 91),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z7833 u46 46),(R u91 Z522 91)⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R Z2161 u46 46),Z6066,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3011 57),(R Z7005 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1487,(R (R Z5512 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 Z2444 111),Z6330,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u128 Z3244 128),(R Z7168 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,(R Z7419 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R Z4670 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6733,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3793,Z7641,(R u4 Z340 4)⟩,⟨Z1180,(R Z5048 u79 79),Z1180,Z1180⟩,⟨Z2007,Z5808,Z2007,Z2007⟩,⟨(R u128 Z2905 128),Z6899,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4140 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1369 91),Z5283,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u111 Z2228 111),Z6130,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3073 u64 64),Z7058,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4450 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u14 Z1519 14),(R Z5550 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,⟨Z3327,Z7195,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,Z7294,(R u1 Z13 1)⟩,⟨(R Z916 u114 114),(R Z4488 u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u91 Z1597 91),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2667,Z6494,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z180 1),Z3674,(R Z7457 u46 46),(R u1 Z180 1)⟩,⟨Z1108,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1108,Z1108⟩,⟨(R u53 Z1885 53),(R (R Z5687 u112 112) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6774,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3860,Z7703,(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2055,Z5966,Z2055,Z2055⟩,⟨(R u121 Z2937 121),(R Z6928 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4242,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5348 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6218 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7085,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7333,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4561 u106 106) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1736,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1736,Z1736⟩,⟨Z2691,Z6570,Z2691,Z2691⟩⟩,⟨⟨Z251,Z3718,Z7502,Z251⟩,⟨Z1127,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1127,Z1127⟩,⟨(R Z1945 u46 46),Z5744,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),(R Z6802 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z464,Z3883,(R Z7787 u46 46),Z464⟩,⟨(R u121 Z1279 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z6030,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R Z6967 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z4372 u32 32) u96 96),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1469,(R Z5398 u112 112),Z1469,Z1469⟩,⟨(R u111 Z2334 111),(R Z6280 u46 46),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u128 Z3198 128),Z7132,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3547,(R Z7388 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4627 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1805,Z1805⟩,⟨(R u53 Z2726 53),(R Z6658 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z304,Z3760,Z7568,Z304⟩,⟨Z1161,(R (R Z5017 u79 79) u106 106),Z1161,Z1161⟩,⟨Z1972,(R (R Z5775 u106 106) u114 114),Z1972,Z1972⟩,⟨(R Z2883 u64 64),(R Z6874 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4096 u79 79) u112 112),Z546,Z546⟩,⟨Z1328,Z5254,Z1328,Z1328⟩,⟨(R Z2210 u47 47),Z6078,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7023 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z760 14),(R (R Z4435 u32 32) u96 96),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨Z1497,(R (R Z5516 u32 32) u96 96),Z1497,Z1497⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),Z6350,(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩,⟨(R u111 Z3256 111),Z7177,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,Z7425,(R u68 Z161 68)⟩,⟨Z1076,(R Z4682 u114 114),Z1076,Z1076⟩,⟨(R u4 Z1837 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6737,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3800,Z7646,(R u4 Z347 4)⟩,⟨Z1189,(R (R Z5075 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u111 Z2012 111),(R Z5819 u112 112),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2917 57),Z6905,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4158,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1374 91),(R Z5299 u114 114),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,⟨(R u128 Z3083 128),Z7063,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4454 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1533,(R Z5560 u114 114),Z1533,Z1533⟩,⟨Z2583,Z6422,Z2583,Z2583⟩,⟨Z3341,Z7200,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,Z7298,(R u1 Z17 1)⟩,⟨(R Z941 u27 27),(R Z4515 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6510,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3682,(R Z7464 u46 46),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z4969 u79 79) u106 106),Z1115,Z1115⟩,⟨(R u117 Z1903 117),(R Z5695 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z6781,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,Z7735,(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z5154 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,Z5982,Z2066,Z2066⟩,⟨(R u121 Z2941 121),Z6936,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4270,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1420 u32 32),Z5352,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6236,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7091 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7349 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z4566 u106 106) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5621 u32 32) u96 96),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2710,(R Z6586 u46 46),Z2710,Z2710⟩⟩,⟨⟨Z270,Z3727,Z7516,Z270⟩,⟨Z1132,(R Z4993 u79 79),Z1132,Z1132⟩,⟨(R Z1950 u46 46),(R (R Z5754 u106 106) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2836 117),Z6829,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3963,Z7803,(R Z490 u106 106)⟩,⟨Z1299,(R (R Z5239 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z6040,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2976 121),Z6982,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z710,(R Z4396 u112 112),Z710,Z710⟩,⟨Z1473,(R Z5405 u114 114),Z1473,Z1473⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6302,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3209,Z7145,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,Z7399,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4651 u112 112) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z6676 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3775,Z7592,(R Z328 u79 79)⟩,⟨Z1166,(R (R Z5029 u79 79) u112 112),Z1166,Z1166⟩,⟨Z1976,(R Z5783 u106 106),Z1976,Z1976⟩,⟨Z2895,Z6885,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z555 4),(R Z4110 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1334,Z5266,Z1334,Z1334⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7038,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1505,(R (R Z5520 u32 32) u96 96),Z1505,Z1505⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6370,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u128 Z3301 128),Z7182,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3632,Z7434,(R u68 Z165 68)⟩,⟨Z1088,Z4702,Z1088,Z1088⟩,⟨(R u68 Z1853 68),(R Z5653 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6742,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3826,Z7655,(R u68 Z361 68)⟩,⟨(R Z1204 u32 32),(R (R Z5102 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u111 Z2023 111),(R (R Z5839 u112 112) u114 114),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2922 57),Z6910,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4175,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1379 91),(R Z5333 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2248,Z6170,Z2248,Z2248⟩,⟨Z3088,Z7069,Z3088,Z3088⟩⟩,⟨⟨Z864,(R (R Z4458 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1548 u96 96),(R Z5570 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2634,(R Z6434 u46 46),Z2634,Z2634⟩,⟨Z3355,(R Z7234 u46 46),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7302,(R u65 Z22 65)⟩,⟨Z956,(R Z4532 u114 114),Z956,Z956⟩,⟨(R u65 Z1703 65),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,Z6538,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3694,(R Z7475 u46 46),(R u65 Z214 65)⟩,⟨Z1119,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1119,Z1119⟩,⟨(R u117 Z1911 117),(R Z5709 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2808 53),Z6787,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3875,Z7743,(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R Z5177 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2078 u112 112),Z5994,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2945 121),Z6941,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4291 u114 114),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u91 Z1429 91),(R (R Z5375 u106 106) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6250,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3158,(R Z7114 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3505,(R Z7358 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4578 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1787,Z1787⟩,⟨(R Z2716 u114 114),(R Z6614 u46 46),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3735,Z7522,(R Z280 u78 78)⟩,⟨Z1146,(R (R Z5006 u79 79) u114 114),Z1146,Z1146⟩,⟨Z1961,(R Z5758 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2846 117),Z6843,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4068 u79 79),Z7818,(R Z514 u27 27)⟩,⟨Z1311,(R (R Z5243 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2138,Z6050,Z2138,Z2138⟩,⟨(R u57 Z3000 57),Z6996,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z717,(R (R Z4422 u32 32) u96 96),Z717,Z717⟩,⟨Z1478,Z5416,Z1478,Z1478⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6314,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7154 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3585,(R Z7407 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z4657 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6719,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3782,(R Z7623 u46 46),(R Z333 u79 79)⟩,⟨Z1176,(R (R Z5038 u79 79) u112 112),Z1176,Z1176⟩,⟨Z2000,(R Z5803 u114 114),Z2000,Z2000⟩,⟨Z2901,Z6892,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z563 4),Z4126,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R (R Z5271 u106 106) u114 114),Z1338,Z1338⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨Z3052,Z7053,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z4446 u32 32) u96 96) u114 114),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1509,(R Z5542 u106 106),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6382,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),Z7190,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3641,Z7442,(R u68 Z169 68)⟩,⟨Z1098,Z4722,Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R (R Z5666 u106 106) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),Z6749,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3830,(R Z7678 u46 46),(R u68 Z371 68)⟩,⟨Z1209,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1209,Z1209⟩,⟨Z2033,(R Z5845 u112 112),Z2033,Z2033⟩,⟨(R u57 Z2929 57),Z6919,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4201 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u91 Z1386 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2261,Z6182,Z2261,Z2261⟩,⟨Z3092,Z7073,Z3092,Z3092⟩⟩,⟨⟨Z887,(R (R Z4464 u32 32) u96 96),Z887,Z887⟩,⟨Z1553,(R (R Z5589 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2647,Z6456,Z2647,Z2647⟩,⟨Z3375,Z7252,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R Z7279 u46 46),(R u1 Z7 1)⟩,⟨(R Z913 u114 114),Z4472,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u91 Z1590 91),(R (R Z5595 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2661,(R Z6478 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3649,Z7451,(R u68 Z174 68)⟩,⟨Z1104,(R (R Z4930 u79 79) u112 112),Z1104,Z1104⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6768,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R Z7693 u46 46),(R u68 Z379 68)⟩,⟨Z1221,(R (R Z5123 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2050,Z5954,Z2050,Z2050⟩,⟨(R u121 Z2934 121),Z6925,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4231 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1392 91),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,Z6206,Z2276,Z2276⟩,⟨(R u128 Z3097 128),Z7080,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,(R Z7316 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4550,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1729,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨Z2681,(R Z6554 u46 46),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z242 14),Z3712,Z7491,(R u14 Z242 14)⟩,⟨Z1124,(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114),Z1124,Z1124⟩,⟨Z1924,(R (R Z5732 u112 112) u114 114),Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z6795,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z447 14),Z3880,(R Z7759 u46 46),(R u14 Z447 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5222 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R Z6014 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6961,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4310,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨(R u111 Z2325 111),Z6270,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R Z3183 u46 46),Z7126,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,(R Z7379 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4604,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,(R (R Z5630 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u53 Z2723 53),(R Z6640 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z301,Z3756,Z7540,Z301⟩,⟨Z1157,(R (R (R Z5014 u79 79) u106 106) u112 112),Z1157,Z1157⟩,⟨Z1969,(R (R Z5770 u106 106) u112 112),Z1969,Z1969⟩,⟨Z2878,(R Z6859 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z529 91),(R Z4076 u79 79),Z7835,(R u91 Z529 91)⟩,⟨Z1320,(R Z5248 u106 106),Z1320,Z1320⟩,⟨(R Z2162 u46 46),Z6070,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3013 57),(R Z7012 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1490,(R (R Z5513 u32 32) u96 96),Z1490,Z1490⟩,⟨(R (R u111 Z2448 111) u112 112),(R Z6334 u46 46),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7173,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,Z7421,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z4672 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6734,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3794,Z7643,(R u4 Z341 4)⟩,⟨Z1181,(R Z5053 u79 79),Z1181,Z1181⟩,⟨(R u111 Z2008 111),Z5811,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2908,Z6901,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z580 68),Z4142,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1370 91),(R Z5286 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2232 111),Z6138,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3074 u64 64),Z7059,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4451 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u14 Z1520 14),(R Z5553 u114 114),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2580,Z6406,Z2580,Z2580⟩,⟨Z3331,Z7196,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z7295,(R u1 Z14 1)⟩,⟨Z917,(R Z4491 u114 114),Z917,Z917⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2668,Z6502,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z186 1),Z3675,Z7459,(R u1 Z186 1)⟩,⟨Z1110,(R (R Z4946 u79 79) u114 114),Z1110,Z1110⟩,⟨(R u53 Z1888 53),(R Z5692 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),(R Z6775 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R Z7719 u46 46),(R u1 Z398 1)⟩,⟨Z1231,(R Z5138 u106 106),Z1231,Z1231⟩,⟨Z2056,Z5970,Z2056,Z2056⟩,⟨(R u121 Z2938 121),Z6933,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4258,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5349 u32 32) u96 96),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6220 u46 46),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7087,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7334,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R Z4562 u106 106) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1738,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1738,Z1738⟩,⟨Z2692,Z6577,Z2692,Z2692⟩⟩,⟨⟨Z257,Z3719,Z7504,Z257⟩,⟨Z1128,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1128,Z1128⟩,⟨(R Z1946 u46 46),Z5745,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2833 117),(R Z6814 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z469,Z3884,(R Z7792 u46 46),Z469⟩,⟨(R u121 Z1280 121),(R (R Z5236 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6034,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),Z6972,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z706,Z4378,Z706,Z706⟩,⟨Z1470,(R Z5399 u112 112),Z1470,Z1470⟩,⟨(R u111 Z2336 111),Z6286,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u128 Z3199 128),(R Z7133 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,Z7390,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,Z4630,Z1018,Z1018⟩,⟨Z1808,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R Z6660 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z306,Z3761,(R Z7574 u46 46),Z306⟩,⟨Z1163,(R (R Z5018 u79 79) u106 106),Z1163,Z1163⟩,⟨Z1973,(R (R Z5776 u106 106) u114 114),Z1973,Z1973⟩,⟨(R u128 Z2890 128),Z6876,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4100 u79 79) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R Z5258 u106 106),Z1329,Z1329⟩,⟨(R Z2212 u47 47),Z6082,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7027 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4438 u32 32) u96 96),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1498,(R (R Z5517 u32 32) u96 96),Z1498,Z1498⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),Z6354,(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,⟨(R u128 Z3291 128),Z7178,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3599,Z7428,(R u68 Z162 68)⟩,⟨Z1077,Z4693,Z1077,Z1077⟩,⟨(R u4 Z1838 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6738,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3801,Z7647,(R u4 Z351 4)⟩,⟨Z1192,(R Z5082 u114 114),Z1192,Z1192⟩,⟨(R u111 Z2014 111),(R Z5822 u112 112),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2918 57),Z6906,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4164 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1375 91),Z5308,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨(R u128 Z3084 128),(R Z7064 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4455 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1535,(R (R Z5566 u112 112) u114 114),Z1535,Z1535⟩,⟨Z2585,Z6425,Z2585,Z2585⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z7299,(R u1 Z18 1)⟩,⟨(R Z942 u27 27),Z4520,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1694 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6514,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3684,Z7468,(R u65 Z208 65)⟩,⟨Z1116,(R (R Z4972 u79 79) u112 112),Z1116,Z1116⟩,⟨(R u117 Z1905 117),Z5698,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z6782,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,Z7736,(R u65 Z422 65)⟩,⟨Z1235,Z5162,Z1235,Z1235⟩,⟨Z2068,Z5986,Z2068,Z2068⟩,⟨(R u121 Z2942 121),Z6937,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4274 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u91 Z1422 91),(R Z5356 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7098,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7353,Z35⟩,⟨(R u4 Z989 4),(R (R Z4567 u106 106) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5622 u32 32) u96 96),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R Z2713 u114 114),Z6602,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3729,Z7517,(R Z275 u78 78)⟩,⟨Z1134,(R Z4994 u79 79),Z1134,Z1134⟩,⟨Z1954,(R (R Z5755 u106 106) u114 114),Z1954,Z1954⟩,⟨(R u117 Z2843 117),(R Z6835 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4052 u79 79),(R Z7804 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1300,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z6042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2979 121),Z6985,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z711,(R Z4398 u114 114),Z711,Z711⟩,⟨Z1474,(R Z5407 u114 114),Z1474,Z1474⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6306,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3211,Z7147,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3581,Z7400,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4652 u112 112) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1816,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z6682,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3776,(R Z7593 u46 46),(R Z329 u79 79)⟩,⟨Z1167,(R (R Z5030 u79 79) u114 114),Z1167,Z1167⟩,⟨Z1977,(R Z5786 u106 106),Z1977,Z1977⟩,⟨(R u128 Z2896 128),Z6886,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4112 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,(R Z5268 u106 106),Z1335,Z1335⟩,⟨(R u111 Z2220 111),Z6102,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3039 121),Z7042,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z773 14),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u14 Z1506 14),(R Z5532 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6374,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R Z3311 u112 112) 128),Z7183,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,Z7438,(R u68 Z166 68)⟩,⟨Z1090,Z4708,Z1090,Z1090⟩,⟨(R u68 Z1854 68),(R Z5657 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z6743,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3827,(R Z7656 u46 46),(R u68 Z365 68)⟩,⟨Z1205,Z5107,Z1205,Z1205⟩,⟨Z2026,(R (R Z5842 u112 112) u114 114),Z2026,Z2026⟩,⟨(R u57 Z2926 57),Z6911,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z595,Z4178,Z595,Z595⟩,⟨(R u91 Z1381 91),(R Z5334 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2253,Z6172,Z2253,Z2253⟩,⟨(R u128 Z3089 128),Z7070,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z879,(R (R Z4459 u32 32) u96 96),Z879,Z879⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5571 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2635,Z6442,Z2635,Z2635⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R Z7303 u46 46),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),Z4534,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1706,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨Z2677,Z6542,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3696,Z7477,(R u65 Z218 65)⟩,⟨Z1120,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1120,Z1120⟩,⟨(R u117 Z1913 117),(R (R Z5710 u106 106) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),Z6788,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R Z7744 u46 46),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5179 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2079,Z5998,Z2079,Z2079⟩,⟨Z2946,(R Z6942 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z663 14),Z4294,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u91 Z1430 91),(R (R Z5376 u106 106) u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2320 u46 46),Z6254,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7118,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,Z7360,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4582 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1788,Z1788⟩,⟨Z2717,Z6622,Z2717,Z2717⟩⟩,⟨⟨Z281,Z3737,Z7525,Z281⟩,⟨Z1151,(R Z5008 u79 79),Z1151,Z1151⟩,⟨Z1963,(R (R Z5761 u106 106) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R Z6844 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z515,(R (R (R Z4069 u32 32) u79 79) u96 96),Z7821,Z515⟩,⟨Z1313,(R (R Z5244 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2151,Z6054,Z2151,Z2151⟩,⟨(R u57 Z3001 57),(R Z6997 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z719,(R (R Z4425 u32 32) u96 96),Z719,Z719⟩,⟨Z1479,(R (R Z5509 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2438 111),Z6318,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7159 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z7409,(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z4659 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6725,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,Z3784,Z7633,Z334⟩,⟨Z1177,(R (R Z5042 u79 79) u114 114),Z1177,Z1177⟩,⟨(R Z2001 u47 47),(R Z5804 u114 114),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u128 Z2902 128),Z6893,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4137 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,(R Z5273 u106 106),Z1339,Z1339⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨Z3060,Z7055,Z3060,Z3060⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R Z4447 u32 32) u96 96) u114 114),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u14 Z1510 14),(R Z5543 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7191,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3642,Z7444,(R u68 Z170 68)⟩,⟨Z1100,Z4728,Z1100,Z1100⟩,⟨(R u68 Z1862 68),(R Z5667 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),(R Z6760 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R Z7683 u46 46),(R u68 Z372 68)⟩,⟨Z1211,(R (R Z5118 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2035,(R Z5852 u112 112),Z2035,Z2035⟩,⟨(R u121 Z2930 121),Z6920,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4202 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u91 Z1388 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2264,Z6186,Z2264,Z2264⟩,⟨Z3093,Z7074,Z3093,Z3093⟩⟩,⟨⟨Z890,(R (R Z4465 u32 32) u96 96),Z890,Z890⟩,⟨Z1567,(R (R Z5590 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2648,Z6462,Z2648,Z2648⟩,⟨Z3382,(R Z7253 u46 46),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R Z7283 u46 46),(R u1 Z10 1)⟩,⟨(R Z914 u114 114),(R Z4476 u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u91 Z1592 91),(R (R Z5596 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2665,(R Z6480 u46 46),Z2665,Z2665⟩⟩,⟨⟨Z175,Z3651,Z7455,Z175⟩,⟨Z1105,(R Z4933 u79 79),Z1105,Z1105⟩,⟨(R u53 Z1874 53),Z5677,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z6769,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,Z3858,Z7695,Z384⟩,⟨Z1224,(R (R Z5124 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2052,Z5958,Z2052,Z2052⟩,⟨(R u121 Z2935 121),Z6926,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4237,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u91 Z1393 91),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2278,Z6210,Z2278,Z2278⟩,⟨Z3098,Z7083,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7323,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4552,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1734,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨Z2689,(R Z6556 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u14 Z243 14),Z3713,Z7496,(R u14 Z243 14)⟩,⟨Z1125,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1125,Z1125⟩,⟨Z1931,(R Z5737 u112 112),Z1931,Z1931⟩,⟨(R u53 Z2820 53),Z6796,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3881,(R Z7764 u46 46),(R u14 Z453 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5229 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2086 57),(R Z6016 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6964,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4312,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1450,(R Z5391 u114 114),Z1450,Z1450⟩,⟨Z2328,Z6274,Z2328,Z2328⟩,⟨(R u128 Z3196 128),Z7128,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3545,Z7383,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4624 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,(R (R Z5631 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2724 53),Z6646,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z302,Z3758,(R Z7557 u46 46),Z302⟩,⟨Z1158,(R (R (R Z5015 u79 79) u106 106) u114 114),Z1158,Z1158⟩,⟨Z1970,(R (R Z5772 u106 106) u112 112),Z1970,Z1970⟩,⟨(R Z2880 u64 64),(R Z6865 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4080 u79 79),(R Z7838 u46 46),(R u91 Z535 91)⟩,⟨Z1325,(R Z5251 u112 112),Z1325,Z1325⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R Z7018 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z758,(R (R (R Z4432 u32 32) u96 96) u106 106),Z758,Z758⟩,⟨Z1495,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1495,Z1495⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),(R Z6336 u46 46),(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩,⟨(R u128 Z3246 128),Z7175,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,Z7423,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z4674 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R (R Z5647 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6735,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3795,Z7644,(R u4 Z345 4)⟩,⟨Z1182,(R (R Z5060 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2010,Z5814,Z2010,Z2010⟩,⟨(R u57 Z2914 57),Z6902,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4150 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1372 91),Z5290,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2233 111),Z6142,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3075 u64 64),Z7060,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4452 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1522 u32 32),Z5555,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2581,Z6410,Z2581,Z2581⟩,⟨Z3333,Z7197,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,Z7296,(R u1 Z15 1)⟩,⟨(R Z938 u27 27),Z4494,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1663 1),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6506,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z3677,Z7462,(R u65 Z202 65)⟩,⟨Z1113,(R Z4948 u79 79),Z1113,Z1113⟩,⟨(R u53 Z1891 53),(R Z5693 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2783 117),Z6779,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R Z7723 u46 46),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z5148 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2059,Z5974,Z2059,Z2059⟩,⟨(R u121 Z2939 121),Z6934,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4262 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1418 u27 27),(R (R Z5350 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2292 u106 106),Z6226,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7089,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7339 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R Z4563 u106 106) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2697,Z6578,Z2697,Z2697⟩⟩,⟨⟨Z258,Z3721,Z7510,Z258⟩,⟨Z1129,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1129,Z1129⟩,⟨(R Z1948 u46 46),Z5750,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2834 117),Z6819,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3885,(R Z7799 u46 46),(R Z487 u78 78)⟩,⟨Z1288,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6036,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2956 57),Z6976,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,Z4380,Z707,Z707⟩,⟨Z1471,(R Z5400 u112 112),Z1471,Z1471⟩,⟨Z2346,Z6294,Z2346,Z2346⟩,⟨(R u128 Z3200 128),Z7135,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3551,(R Z7393 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4634,Z1023,Z1023⟩,⟨Z1813,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z6666,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,Z3762,Z7576,Z317⟩,⟨Z1164,(R (R Z5023 u79 79) u114 114),Z1164,Z1164⟩,⟨Z1974,(R Z5779 u106 106),Z1974,Z1974⟩,⟨(R u128 Z2893 128),(R Z6879 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4104 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,(R Z5261 u112 112),Z1330,Z1330⟩,⟨Z2213,(R Z6086 u46 46),Z2213,Z2213⟩,⟨(R u121 Z3036 121),(R Z7032 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z765,(R (R Z4440 u32 32) u96 96),Z765,Z765⟩,⟨Z1499,(R (R Z5518 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2472,Z6358,Z2472,Z2472⟩,⟨(R u128 Z3292 128),Z7179,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3613,(R Z7430 u46 46),(R u68 Z163 68)⟩,⟨Z1079,Z4694,Z1079,Z1079⟩,⟨(R u68 Z1848 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6739,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3806,(R Z7648 u46 46),(R u4 Z352 4)⟩,⟨Z1198,Z5085,Z1198,Z1198⟩,⟨(R u111 Z2018 111),(R Z5824 u114 114),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2920 57),Z6907,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4166 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1376 91),Z5310,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2243,(R Z6154 u46 46),Z2243,Z2243⟩,⟨(R u128 Z3085 128),Z7066,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4456 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1544,(R Z5567 u112 112),Z1544,Z1544⟩,⟨Z2613,Z6426,Z2613,Z2613⟩,⟨Z3352,Z7228,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z7300,(R u65 Z20 65)⟩,⟨(R u91 Z948 91),(R Z4528 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1698 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,(R Z6518 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z212 65),Z3690,(R Z7470 u46 46),(R u65 Z212 65)⟩,⟨Z1117,(R (R Z4973 u79 79) u114 114),Z1117,Z1117⟩,⟨(R u117 Z1907 117),Z5699,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z6783,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R Z7737 u46 46),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5166 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z5990,Z2072,Z2072⟩,⟨(R u121 Z2943 121),Z6939,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4282,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1423 91),(R Z5366 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6242,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7107,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3501,Z7356,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4570 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,(R (R Z5623 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2714 u114 114),Z6606,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3732,(R Z7518 u46 46),(R Z276 u78 78)⟩,⟨Z1135,(R Z4998 u79 79),Z1135,Z1135⟩,⟨Z1957,(R Z5756 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2844 117),Z6839,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4056 u79 79),Z7806,(R (R Z492 u78 78) u106 106)⟩,⟨Z1302,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2998 u106 106) u114 114),Z6986,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z713,Z4406,Z713,Z713⟩,⟨Z1475,Z5409,Z1475,Z1475⟩,⟨(R (R Z2398 u78 78) u112 112),Z6310,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7148 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3582,Z7401,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4655 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1817,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1817,Z1817⟩,⟨(R u53 Z2736 53),(R Z6694 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,Z3778,(R Z7601 u46 46),Z330⟩,⟨Z1169,(R Z5032 u79 79),Z1169,Z1169⟩,⟨Z1984,(R Z5787 u106 106),Z1984,Z1984⟩,⟨(R u128 Z2899 128),Z6888,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4118 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,(R Z5269 u106 106),Z1336,Z1336⟩,⟨(R u111 Z2221 111),Z6106,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7048,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1507,(R Z5536 u114 114),Z1507,Z1507⟩,⟨Z2507,Z6377,Z2507,Z2507⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z7184 u46 46),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,Z7439,(R u68 Z167 68)⟩,⟨Z1093,Z4714,Z1093,Z1093⟩,⟨(R u68 Z1857 68),(R Z5663 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R Z6744 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3828,Z7662,(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R (R Z5115 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,(R Z5843 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z6913 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,Z4182,Z599,Z599⟩,⟨(R u91 Z1384 91),Z5337,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2254,Z6174,Z2254,Z2254⟩,⟨(R u128 Z3090 128),Z7071,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z882,(R (R Z4461 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5587 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2639,Z6450,Z2639,Z2639⟩,⟨Z3359,Z7246,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7305,(R u65 Z24 65)⟩,⟨(R u91 Z961 91),Z4536,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1712,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1712,Z1712⟩,⟨Z2678,Z6546,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3707,(R Z7479 u46 46),(R u65 Z219 65)⟩,⟨Z1121,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1121,Z1121⟩,⟨(R u117 Z1914 117),(R Z5714 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),(R Z6789 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R Z7750 u46 46),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z5183,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u112 112),Z6002,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2947 57),Z6944,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4298,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1435,(R Z5379 u106 106),Z1435,Z1435⟩,⟨(R Z2321 u47 47),Z6256,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3180 u64 64),Z7122,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,Z7365,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4588 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,(R (R Z5627 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2718 u114 114),Z6630,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z289,Z3738,Z7526,Z289⟩,⟨Z1153,(R Z5009 u79 79),Z1153,Z1153⟩,⟨Z1965,(R Z5765 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2848 117),Z6846,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z7823 u46 46),(R Z517 u27 27)⟩,⟨Z1314,(R (R Z5245 u32 32) u96 96),Z1314,Z1314⟩,⟨(R Z2157 u46 46),Z6058,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3002 57),Z6999,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z722,(R (R Z4426 u32 32) u96 96),Z722,Z722⟩,⟨Z1481,(R (R Z5510 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2439 111),Z6322,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R Z3237 u47 47),(R Z7163 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3587,Z7412,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R Z4660 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R (R Z5643 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z6727 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3787,Z7634,(R u4 Z335 4)⟩,⟨Z1178,(R (R Z5044 u79 79) u114 114),Z1178,Z1178⟩,⟨(R Z2003 u47 47),(R Z5806 u114 114),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u128 Z2903 128),Z6894,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4138 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,Z5280,Z1340,Z1340⟩,⟨Z2225,Z6122,Z2225,Z2225⟩,⟨Z3062,Z7056,Z3062,Z3062⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R Z4448 u32 32) u96 96) u114 114),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u14 Z1517 14),(R (R Z5544 u106 106) u112 112),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6388 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 (R (R Z3316 u96 96) u112 112) 128),Z7192,(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3644,Z7447,(R u68 Z171 68)⟩,⟨Z1101,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1101,Z1101⟩,⟨(R u68 Z1863 68),(R Z5669 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),Z6764,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3835,Z7688,(R u68 Z373 68)⟩,⟨Z1212,(R (R Z5119 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2038,(R Z5854 u114 114),Z2038,Z2038⟩,⟨(R u121 Z2931 121),Z6921,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z615,(R (R Z4204 u32 32) u96 96),Z615,Z615⟩,⟨(R u91 Z1389 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2266,Z6190,Z2266,Z2266⟩,⟨Z3094,Z7076,Z3094,Z3094⟩⟩,⟨⟨Z895,(R (R Z4466 u32 32) u96 96),Z895,Z895⟩,⟨Z1568,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1568,Z1568⟩,⟨Z2649,Z6466,Z2649,Z2649⟩,⟨Z3385,Z7260,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40549 ok40549)
