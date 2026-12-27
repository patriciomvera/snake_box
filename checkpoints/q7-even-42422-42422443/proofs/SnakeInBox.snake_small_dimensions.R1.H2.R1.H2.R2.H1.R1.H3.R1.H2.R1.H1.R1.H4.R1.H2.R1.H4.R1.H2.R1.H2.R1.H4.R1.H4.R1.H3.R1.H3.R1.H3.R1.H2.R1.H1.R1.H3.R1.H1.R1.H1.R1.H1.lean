import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473693) (lf 103365099634724) (lf 90117)) (node (lf 87650737709102135901454371) (lf 819750793317302300) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 401441) (lf 138555109113976) (lf 401441) (lf 401441)) (node (lf 6510321697) (lf 846758103335731214) (lf 6510321697) (lf 6510321697))) (node (node (lf 11476770955) (lf 3293521) (lf 990910677894529112) (lf 11476770955)) (node (lf 3959791659) (lf 9150404802561591132190) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 1130507970409906202) (lf 14698537163) (lf 14698537163)) (node (lf 15638257833) (lf 675621313334919188) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959233624260750) (lf 119858445107246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 138001058086968) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 130857723297968) (lf 6493947550754970746902) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 120409073868947) (lf 425991) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 138550948364346) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 675616915288408076) (lf 121510733439179) (lf 121510733439179)) (node (lf 8120901689) (lf 747687700647411744) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1597579) (lf 3227943) (lf 7010591507102250238000) (lf 1597579)) (node (lf 125905692565667) (lf 1026922976333217820) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 1044959917515800588) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 7010456380421731205134) (lf 1876195) (lf 1876195))) (node (node (lf 112711552835723) (lf 3277145) (lf 972886377472131142) (lf 112711552835723)) (node (lf 24741897609229) (lf 1116979577060229150) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 138001460477984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811083) (lf 828743699054985236) (lf 811083) (lf 811083))) (node (node (lf 84022336846697872777953286) (lf 102263507337244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 1117005965339246644) (lf 3959873587) (lf 3959873587)) (node (lf 65427317923927) (lf 1130522266477199422) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007267) (lf 1044917583901622294) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 13690830855) (lf 51129505521677) (lf 51129505521677)) (node (lf 105016045559963) (lf 126457528238156) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398294557) (lf 828739301008474124) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007707) (lf 972874282441244704) (lf 1007707) (lf 1007707)))) (node (node (node (lf 581639) (lf 3522869) (lf 990888681219424304) (lf 581639)) (node (lf 127005338427555) (lf 138546787287068) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 1022407285298987028) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497435301) (lf 7010555459613533536270) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 113811198697611) (lf 3457381) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304812916909) (lf 9297942734051098345516) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028331806735) (lf 138001327095844) (lf 61028331806735) (lf 61028331806735)) (node (lf 1663147) (lf 7231916391796985692180) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 1089564) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 15435874356) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 138003205521488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 990874387702579222) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030448159) (lf 1026940568519524357) (lf 52231030448159) (lf 52231030448159)) (node (lf 138551150198956) (lf 14630469716) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053766861) (lf 8117360102938608271372) (lf 139103053766861) (lf 139103053766861)) (node (lf 991329) (lf 12617236512) (lf 991329) (lf 991329)))) (node (node (node (lf 1384581) (lf 3506497) (lf 8117459206319666413624) (lf 1384581)) (node (lf 3825606697) (lf 16643981340) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 124804502634516) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 855761999895183374) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155307) (lf 123156845821996) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632502292496) (lf 1044959919931719728) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980484269) (lf 103364025892884) (lf 16980484269) (lf 16980484269))) (node (node (lf 14564139161) (lf 94566926155820) (lf 14564139161) (lf 14564139161)) (node (lf 105015642841255) (lf 9298276005921082507318) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043081) (lf 6493920523659648335884) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147447) (lf 846777895350632474) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 15436144742) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911243935) (lf 9298167939321234718810) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232641437727) (lf 1044938477039058956) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195149) (lf 6308888608) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 792724799251415078) (lf 548883)) (node (lf 11476983971) (lf 100059182432284) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 137998104789004) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 666610816484802574) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624270987) (lf 3424597) (lf 882809986878046270) (lf 13624270987)) (node (lf 3959775243) (lf 8264979101420431556638) (lf 3959775243) (lf 3959775243)) (node (lf 8043708269824413548682) (lf 137999044821018) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638241481) (lf 693635708623208468) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703017) (lf 126455514972206) (lf 3288703017) (lf 3288703017)) (node (lf 51133264076821) (lf 124807724630084) (lf 51133264076821) (lf 51133264076821)) (node (lf 958563) (lf 7305604289999667413014) (lf 958563) (lf 958563))) (node (node (lf 981886983952621714) (lf 12214919222) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136351858475176) (lf 1008918473160163404) (lf 136351858475176) (lf 136351858475176)) (node (lf 1126020867820241098) (lf 693631310576697356) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905775325369) (lf 90166262005792) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 828759094768107568) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 927853678659469340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 918844288368394372) (lf 137998239006734) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 747675606019473422) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532859376786292772) (lf 9298122870339612098590) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306960629901) (lf 15234367520) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958125) (lf 81369229426708) (lf 1958125) (lf 1958125))) (node (node (lf 100615985504407) (lf 5637373957) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 136347495596084) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1022425980218163268) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 8117315072439892623382) (lf 2023651) (lf 2023651))) (node (node (lf 10478164980977407000588) (lf 13825515598) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276699) (lf 117661569302606) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767885) (lf 76971182915596) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056379) (lf 855785088431357984) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1630343) (lf 3473719) (lf 882808893406216248) (lf 1630343)) (node (lf 8486285992611741450374) (lf 1008926169741606940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 1022418280415428628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 792711606051405838) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842263877932630150) (lf 3408231) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 1044959919126413348) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315693613) (lf 792714904586289172) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 783713205641134110) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 102266795671606) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 138003205570648) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 103364428038170) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 14630838362) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 15301640276) (lf 4228341815) (lf 4228341815)) (node (lf 1135030266232520908) (lf 7231952416195958210572) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260675) (lf 104458973855776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646737) (lf 3375437) (lf 882809993186279486) (lf 1646737)) (node (lf 11879653543) (lf 7527055295275178770462) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 138001326981142) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 882783597659455502) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3473779) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 138001327259704) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 7969849205141493235732) (lf 7449927727) (lf 7449927727))) (node (node (lf 50029859676187) (lf 11543830572) (lf 50029859676187) (lf 50029859676187)) (node (lf 7010591510958326464662) (lf 113262180548666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570696) (lf 7231790286609372577804) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 8117396139432208695322) (lf 16712130791) (lf 16712130791))) (node (node (lf 104464276177038) (lf 16912523388) (lf 104464276177038) (lf 104464276177038)) (node (lf 105015844192414) (lf 126458467762266) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510338141) (lf 855760901323079692) (lf 6510338141) (lf 6510338141)) (node (lf 3162383) (lf 1044956066809085984) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 8560118003799113007142) (lf 1335429)) (node (lf 55528894275619) (lf 426012) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 124807187365900) (lf 14161633475) (lf 14161633475)) (node (lf 15101296856) (lf 6789077437138304417806) (lf 15101296856) (lf 15101296856))) (node (node (lf 1155085) (lf 3359063) (lf 104459913527358) (lf 1155085)) (node (lf 11611234443) (lf 918821191039942686) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 137999849668640) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016073) (lf 7010456383720266088468) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801187861) (lf 3244417) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702697) (lf 981884780365135924) (lf 11879702697) (lf 11879702697)) (node (lf 102762089264516544363790356) (lf 124809066807384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974931) (lf 828744798566613014) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 1026922976333217797) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 9150548943038434689100) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 7010456379322219577356) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136904835801273) (lf 972868784883023904) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 565253) (lf 3408175) (lf 8117423173124600873008) (lf 565253)) (node (lf 56628003266595) (lf 1026932871938015260) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026932878649892996) (lf 124807187382286) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 855761998686978062) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863553039) (lf 3162463) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915728511147) (lf 119857371365406) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472097464460) (lf 138003473989664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941675) (lf 1044916484389994516) (lf 1941675) (lf 1941675))) (node (node (lf 118208171532435) (lf 123154362794012) (lf 118208171532435) (lf 118208171532435)) (node (lf 837769598262853778) (lf 1117012562409111604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 1130522266879852612) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 846777895082197014) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 688133) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 126457662455886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555702301) (lf 846766899294666764) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104127525053) (lf 972878680487821344) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 990895284463304760) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 1026943867054456860) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 138001326964756) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 828740403070435342) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3539303) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 113261241024556) (lf 1433647) (lf 1433647)) (node (lf 130855776895118) (lf 1022421580158320678) (lf 130855776895118) (lf 130855776895118)) (node (lf 1941733) (lf 7969822183543728963604) (lf 1941733) (lf 1941733))) (node (node (lf 3825475609) (lf 86870478979102) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 12214501430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 639588115048153100) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 972862187813208090) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882882575) (lf 15033171975) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 9150566962934502342742) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034767) (lf 8560117989505461846028) (lf 53332690034767) (lf 53332690034767)) (node (lf 3514795) (lf 1044939574134423584) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 3539277) (lf 1044939579771912254) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 819741997224329246) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 137998776385558) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755017) (lf 78071634460686) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 105015105904783) (lf 100067235512366) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107619411) (lf 1022425979412856888) (lf 6107619411) (lf 6107619411)) (node (lf 1958063) (lf 8117450179329202356244) (lf 1958063) (lf 1958063))) (node (node (lf 50031738707979) (lf 11678031918) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653869361651826838) (lf 9150566947541339553850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454455960) (lf 666609716973174796) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16577781943) (lf 103364428546074) (lf 16577781943) (lf 16577781943))) (node (node (lf 53328528793629) (lf 819741997224149020) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228325409) (lf 126458870415456) (lf 4228325409) (lf 4228325409)) (node (lf 6510338129) (lf 76972122832908) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 846773497975144484) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 103365233852454) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 12214255644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 1022425976460066828) (lf 55531042021443) (lf 55531042021443)) (node (lf 827491) (lf 8117243010447808053262) (lf 827491) (lf 827491))) (node (node (lf 42334217805837) (lf 3490135) (lf 891820483728162884) (lf 42334217805837)) (node (lf 12550758563) (lf 8412643126002923978782) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 138001057775648) (lf 51132727140365) (lf 51132727140365)) (node (lf 893027) (lf 8117261028144852451348) (lf 893027) (lf 893027))) (node (node (lf 10000416900) (lf 3489890309) (lf 10000416900) (lf 10000416900)) (node (lf 797232803100295312) (lf 1008908577555300404) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400518164) (lf 16845865054) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 891795194289324054) (lf 679987) (lf 679987))) (node (node (lf 51129237069845) (lf 112159246417996) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104749883086422042) (lf 119860458373196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 68725987057755) (lf 8117261023746805940236) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531562716496056) (lf 855780690384781344) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1613957) (lf 3391797) (lf 882802290296651824) (lf 1613957)) (node (lf 100616656707747) (lf 13825064988) (lf 100616656707747) (lf 100616656707747)) (node (lf 118211393167559) (lf 137998239399950) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705812644037) (lf 990869989521358862) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 96217938927759) (lf 3375457) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460059277) (lf 125354929586206) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 1022418281489170468) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 8117306064141126238228) (lf 1958059) (lf 1958059))) (node (node (lf 7895918115861830975622) (lf 126452763508764) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716797751741530132) (lf 1135030259721961524) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804250415255) (lf 1130522267014070342) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 990895282181603350) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121431) (lf 1135024762902249558) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021037) (lf 14362001492) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556701) (lf 6789194529629104635916) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548160517701820) (lf 107764756545568) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384583) (lf 3350935) (lf 855785089639366712) (lf 1384583)) (node (lf 7046766631) (lf 1035953265466703900) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1022425976996937748) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 990895281644732430) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3457387) (lf 2214731789) (lf 2214731789)) (node (lf 25841409253391) (lf 8412679162496524402732) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 1044959919260631078) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 882808890990297108) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416393367) (lf 1134993976576671774) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 119858981978166) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297449857048) (lf 8117206980551277395980) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 138555110105316) (lf 7231916395095520575514) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 86441664369572614550798350) (lf 15301927012) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638576082975) (lf 125358687682646) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332689936415) (lf 103363488907276) (lf 53332689936415) (lf 53332689936415)) (node (lf 3227913) (lf 108857020432416) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2885787659) (lf 3178833) (lf 108864268386374) (lf 2885787659)) (node (lf 15637881001) (lf 10603626526) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 828747000475746330) (lf 13758980291) (lf 13758980291)) (node (lf 13282196222757233557544) (lf 6789077440436839301140) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 1008901980485746734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1022435875017654328) (lf 14430134467) (lf 14430134467)) (node (lf 16040927409) (lf 972858889681436692) (lf 16040927409) (lf 16040927409))) (node (node (lf 120407194820755) (lf 119852807651333) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 9150611983537613340730) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 6493929530858903093260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295481) (lf 990876586591518746) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6509830173) (lf 1026907583170199580) (lf 6509830173) (lf 6509830173)) (node (lf 516129) (lf 136354743648356) (lf 516129) (lf 516129)) (node (lf 6510321753) (lf 5682263785514463297550) (lf 6510321753) (lf 6510321753)) (node (lf 3162395) (lf 846777896021721124) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 855774095462613028) (lf 155653)) (node (lf 11208532131) (lf 837765192095219740) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969377509408) (lf 666609717308719116) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 6510288977) (lf 7010429358823966933006) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3342673) (lf 120958896291932) (lf 13624254603)) (node (lf 3020251147) (lf 100066161770526) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 137999044706330) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 8117243013746342936596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8412724199592309817390) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 1044936275599843384) (lf 48933972369477) (lf 48933972369477)) (node (lf 15973843120) (lf 6789095455934860443670) (lf 15973843120) (lf 15973843120))) (node (node (lf 120409073868939) (lf 1105972) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614297257) (lf 113263388508236) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 8117243009348296425484) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 792723697592205344) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335443) (lf 3309863) (lf 7231952435987167510576) (lf 1335443)) (node (lf 125905692598437) (lf 1035930175722176540) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 1130485979371716622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 8117261024846317568014) (lf 1892579) (lf 1892579))) (node (node (lf 112711552868493) (lf 3293529) (lf 990910671452045392) (lf 112711552868493)) (node (lf 26941055082509) (lf 1134993975838146590) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 124807723647008) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 103364025384980) (lf 811051) (lf 811051))) (node (node (lf 84023517438318590189256710) (lf 102263641554972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 13825065012) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 124807321206846) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 6789140491931134230550) (lf 2007251) (lf 2007251))) (node (node (lf 51129237020685) (lf 13691314252) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648939) (lf 136353133035596) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 103363488514060) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007675) (lf 990888681219162144) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1171591) (lf 3359031) (lf 96763332132912) (lf 1171591)) (node (lf 127005875298467) (lf 688156) (lf 127005875298467) (lf 127005875298467)) (node (lf 7896134315035445444742) (lf 1022408384810631188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229124) (lf 7231916388498450808846) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113811198828687) (lf 3506533) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 1130507971080994852) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 7305703368091958116372) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1677910037) (lf 229383) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 1135043453861691444) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270018969750) (lf 15234482256) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121131093) (lf 738675003700281370) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 1135026961925505114) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198956) (lf 1026943867054456916) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218701) (lf 792710506539778060) (lf 139103322218701) (lf 139103322218701)) (node (lf 211114555015264) (lf 127555966140448) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 1646725) (lf 3547567) (lf 972878680488017976) (lf 1646725)) (node (lf 7046832169) (lf 16912449564) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 8117423154432903200782) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 97318524510351) (lf 125355869110316) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632502259728) (lf 103366441852984) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906480301) (lf 1044938477575929876) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667668) (lf 11543085061) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642841239) (lf 136351656640566) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043033) (lf 6789068428839538032652) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 7010591495007622332442) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421510402190) (lf 16643981317) (lf 87421510402190) (lf 87421510402190)) (node (lf 105015642808479) (lf 123159932829786) (lf 105015642808479) (lf 105015642808479)) (node (lf 12913153249393756520478) (lf 7231979437793722482700) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3244301) (lf 990910671452045344) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 792724800190939174) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 102258474123292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 106389051217826615441096736) (lf 5682272792713718054926) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 11476885643) (lf 3473749) (lf 891817185193279550) (lf 11476885643)) (node (lf 11745468587) (lf 8412553054010376405022) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1044959918455324698) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 6493947549655459119124) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288702993) (lf 136351119769646) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 124807858847814) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 8117261029244364079126) (lf 958547) (lf 958547))) (node (node (lf 981886983952621706) (lf 918836583665713157) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 136351858475160) (lf 1117004865827668044) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126020867820241050) (lf 6493947545257412608012) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905641238745) (lf 792724797103849504) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 106501) (lf 3457325) (lf 990895283926433840) (lf 106501)) (node (lf 1026915284114751620) (lf 112155823800348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 1130494775464869902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971973) (lf 792711602964267022) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 918828891447050372) (lf 3473755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11068532859376786292748) (lf 117658348077086) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062970472097464516) (lf 16844980256) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941731) (lf 972858889278324756) (lf 1941731) (lf 1941731))) (node (node (lf 118208171548823) (lf 9060384796) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 688180) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1130512371275055172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 7231916392896497319958) (lf 2023635) (lf 2023635))) (node (node (lf 10478164982626875768844) (lf 13825531982) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911211163) (lf 119860592590926) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057749) (lf 972854491231813644) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 882806686598234144) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204805) (lf 3522871) (lf 891816092660973624) (lf 204805)) (node (lf 8486322021408760414342) (lf 1117012562409111580) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 828743703551475732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 846777894545326094) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581174406) (lf 3424615) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532684431) (lf 1022418281623388198) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 846777894947979284) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 86870478716958) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 112162400469046) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1044959922616074328) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566517) (lf 855768595756744730) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 1026943867054456837) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 15435874388) (lf 4228341807) (lf 4228341807)) (node (lf 138553297944780) (lf 7969822179145682452492) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326211) (lf 972881979022753824) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384601) (lf 3440973) (lf 104466221760574) (lf 1384601)) (node (lf 12416524455) (lf 783713202218582046) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1130512368188047382) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 882783598598979598) (lf 1908841) (lf 1908841))) (node (node (lf 96766755192972) (lf 3506547) (lf 96766755192972) (lf 96766755192972)) (node (lf 131404458762415) (lf 138550008840236) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 1022421581366280248) (lf 6107603027) (lf 6107603027)) (node (lf 7449731119) (lf 8117423157731438084116) (lf 7449731119) (lf 7449731119))) (node (node (lf 50031738724379) (lf 1008901983103090734) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 12482936890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 666609716033650700) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130775) (lf 828747000140202010) (lf 16712130775) (lf 16712130775))) (node (node (lf 855771350710796430) (lf 16912539772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015844126878) (lf 136354072559706) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018385) (lf 8560145011103226118156) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 127550328913952) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 855787294433984550) (lf 1597573)) (node (lf 55528357437477) (lf 837769590141796380) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 138001326899212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843420) (lf 846759202847375374) (lf 1843420) (lf 1843420))) (node (node (lf 42333143932939) (lf 3408215) (lf 8117540274411494113342) (lf 42333143932939)) (node (lf 11745452195) (lf 8486421095098641645598) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688525) (lf 124806381305888) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712016041) (lf 7231817312605183361044) (lf 16712016041) (lf 16712016041))) (node (node (lf 83418980732527781374738436) (lf 3277185) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702673) (lf 1008906378532012084) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 138003206340696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974899) (lf 103364159602710) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 12483338298) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909034) (lf 117661435084876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 7305604284502109274124) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 91265773649952) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1155205) (lf 3457327) (lf 855780692532379696) (lf 1155205)) (node (lf 56628540203047) (lf 1117004865827602460) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 138001326915598) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 891790796242812942) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863667727) (lf 3244383) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292621) (lf 9298167906335885885470) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 15234482208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958115) (lf 846766899831537684) (lf 1958115) (lf 1958115))) (node (node (lf 118209782145171) (lf 125351036682245) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 14630469684) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 1044959921273897028) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 7010591492808599076886) (lf 2056371) (lf 2056371))) (node (node (lf 34636831121435) (lf 1089620) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150619963546) (lf 136353267253326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 7010501415318493364236) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 990893079265738784) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1106053) (lf 3473723) (lf 103366441812024) (lf 1106053)) (node (lf 2751782949) (lf 1035951066443415580) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1022421578950361108) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 855787292823371790) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3309929) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 963864884029325356) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855776862350) (lf 1130507971215212582) (lf 130855776862350) (lf 130855776862350)) (node (lf 2072813) (lf 8117396136133673811988) (lf 2072813) (lf 2072813))) (node (node (lf 5972959257) (lf 963857190736281630) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091763) (lf 8265105215404137693238) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 6789041407241773760524) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980582645) (lf 990876586591125530) (lf 16980582645) (lf 16980582645))) (node (node (lf 52231030431767) (lf 15033491552) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228243487) (lf 119861129461846) (lf 4228243487) (lf 4228243487)) (node (lf 53332690034719) (lf 855787292689154060) (lf 53332690034719) (lf 53332690034719)) (node (lf 3383707) (lf 107757508788256) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3440975) (lf 891820490975920196) (lf 1138699)) (node (lf 15637749925) (lf 86867056164894) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1044959918186889238) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 972855591146553358) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 105015105872015) (lf 102266258800686) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 1130512370469748792) (lf 6107586627) (lf 6107586627)) (node (lf 16040911055) (lf 882786897133862932) (lf 16040911055) (lf 16040911055))) (node (node (lf 85231410240267290920763402) (lf 11677319175) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 9298140900131284402234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 855768596964950042) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830175) (lf 837756396002066460) (lf 6509830175) (lf 6509830175)) (node (lf 516153) (lf 136354475212896) (lf 516153) (lf 516153)) (node (lf 53332689952801) (lf 8117540246923703418892) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 7305703376888051138596) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 855775194974240806) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 918836583665713180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 1130512367516958732) (lf 46734412161093) (lf 46734412161093)) (node (lf 843875) (lf 675618015739559950) (lf 843875) (lf 843875))) (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 891820484667686980) (lf 80999653353768227677749252)) (node (lf 12550758539) (lf 113260301500446) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162573) (lf 15235252256) (lf 59928820162573) (lf 59928820162573)) (node (lf 893003) (lf 693635712783958036) (lf 893003) (lf 893003))) (node (node (lf 10201768068) (lf 8925904924) (lf 10201768068) (lf 10201768068)) (node (lf 1466419) (lf 12482723892) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 127558584074344) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 82468741054486) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069837) (lf 1026932871938015237) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124557991190806554) (lf 9298167931624653324364) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555816989) (lf 693631314737446924) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121530463204868280) (lf 882802288551657504) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 122887) (lf 3424565) (lf 891809488611885104) (lf 122887)) (node (lf 127004935774371) (lf 119852807913500) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393151171) (lf 137998239514638) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644005) (lf 78071634067470) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511141) (lf 126454441230366) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 828752499644497956) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 6494001592850987663380) (lf 1859787) (lf 1859787))) (node (node (lf 7896026202252887867526) (lf 126452897726492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568007182266614972436) (lf 15033172020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108004270019068102) (lf 124807858077766) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9224480056518695862450) (lf 103364160110614) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165847) (lf 14362386518) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685099180) (lf 1008926169741606996) (lf 12685099180) (lf 12685099180)) (node (lf 68725718491165) (lf 7231916387398939181068) (lf 68725718491165) (lf 68725718491165)) (node (lf 9335178535360133824700) (lf 12617121824) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646727) (lf 3375425) (lf 8117423177522647384120) (lf 1646727)) (node (lf 3288670245) (lf 1117018059967332380) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 124804502519828) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 103363623239694) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 3506539) (lf 3288473613) (lf 3288473613)) (node (lf 34637770711055) (lf 9150548925446248644652) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 1022418282294476848) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 103364025778196) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877015) (lf 10604290078) (lf 14563877015) (lf 14563877015)) (node (lf 135802505339063) (lf 123157516910646) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 5682263784414951669772) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 792718202181648410) (lf 2023543) (lf 2023543))) (node (node (lf 87421577519247) (lf 1135033558995271782) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638307647519) (lf 126458199326806) (lf 34638307647519) (lf 34638307647519)) (node (lf 52232909938767) (lf 972880883000999948) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 108857959956512) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1812062219) (lf 3211601) (lf 118759872987216) (lf 1812062219)) (node (lf 1400875) (lf 7527091324072197799966) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1022418280818081818) (lf 14698520779) (lf 14698520779)) (node (lf 15638257893) (lf 846759203250028564) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 8781442908838841073806) (lf 11677630510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 990893079735795768) (lf 14430134419) (lf 14430134419)) (node (lf 15906709681) (lf 990873288190951444) (lf 15906709681) (lf 15906709681))) (node (node (lf 102815008776331) (lf 123154362794036) (lf 102815008776331) (lf 102815008776331)) (node (lf 8120639543) (lf 125356808634426) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 6789077436038792790028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440164409) (lf 8117540254620284813338) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 87046200935750735069642768) (lf 1134993975837704220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 3825606689) (lf 138553766936676) (lf 3825606689) (lf 3825606689)) (node (lf 53332555800609) (lf 666610812324053006) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277083) (lf 8117396144929766834212) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 7231916401692590342182) (lf 286725)) (node (lf 11476967587) (lf 1026916379263352860) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 1022398488668962828) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332287299617) (lf 666610815545278478) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3375445) (lf 7969876249829001691198) (lf 10403045515)) (node (lf 3959808043) (lf 7527109338470707314718) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1130522264061280282) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915945) (lf 675621314274443284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 123156980039726) (lf 3288719405) (lf 3288719405)) (node (lf 51132995625029) (lf 1044959920468590648) (lf 51132995625029) (lf 51132995625029)) (node (lf 15973810352) (lf 846761402407534614) (lf 15973810352) (lf 15973810352))) (node (node (lf 837756402512576650) (lf 981884780365135877) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136901614297241) (lf 963882476215369804) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 675616916227932172) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 103365099159584) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597587) (lf 3375405) (lf 828759093828583472) (lf 1597587)) (node (lf 774711505958748292) (lf 1116994970222805020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125907840311491) (lf 1130488178395004942) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 693632414249074702) (lf 1859779) (lf 1859779))) (node (node (lf 774698310208405636) (lf 3359067) (lf 118753564754000) (lf 774698310208405636)) (node (lf 59926403915789) (lf 10603888670) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 124807857881120) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 855765297221861396) (lf 614443) (lf 614443))) (node (node (lf 84023517546408279848181766) (lf 112159112134684) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405331) (lf 123151745450036) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 138001460740158) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 846767999477399574) (lf 2007219) (lf 2007219))) (node (node (lf 10478164982626875818004) (lf 1008919575289135182) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 103916399648923) (lf 138552156323916) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 855760899175350284) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072827) (lf 96763331870752) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1237127) (lf 3408183) (lf 8117540266714912718896) (lf 1237127)) (node (lf 127005875364007) (lf 1008923970718318620) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 792714904921833492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 7305703364793423233038) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6420178585566483398790) (lf 3539301) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 11543150636) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 1022424878559035428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 792714903646765076) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 1105948) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 16643981364) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108003719927611542) (lf 16845094992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 792718200034033690) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870935) (lf 14630469637) (lf 34636696870935) (lf 34636696870935)) (node (lf 16912982188) (lf 1135030259721961556) (lf 16912982188) (lf 16912982188)) (node (lf 123160135155916) (lf 846777894411108364) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162371) (lf 882809985133166624) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253521) (lf 3490115) (lf 990893079265935416) (lf 1253521)) (node (lf 7046897705) (lf 7527046288075924013086) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 124804636344342) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 855762000834707470) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731956877) (lf 3391859) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155303) (lf 126455380754476) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632368042000) (lf 124807187726392) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 7231979442191768993812) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 11543814188) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 846758103201513484) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 828746999200677914) (lf 7986798647) (lf 7986798647))) (node (node (lf 104464276209814) (lf 16644087928) (lf 104464276209814) (lf 104464276209814)) (node (lf 860289795624386718) (lf 9150612001129799385178) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12913153249393488019486) (lf 855760900383555596) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260685) (lf 118753564753952) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 846777896155938854) (lf 1138821)) (node (lf 1351717) (lf 123151745187868) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 828739303894351884) (lf 13624729795) (lf 13624729795)) (node (lf 15101296856) (lf 675618011578810382) (lf 15101296856) (lf 15101296856))) (node (node (lf 13624369291) (lf 3490133) (lf 891817186132803646) (lf 13624369291)) (node (lf 11611234467) (lf 9150422816960100646942) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 124805575901216) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 6789095454835348815892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 138550143057966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 15235252304) (lf 51132995510293) (lf 51132995510293)) (node (lf 958515) (lf 693636812295585814) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 102260219002885) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424628641944) (lf 1135019264605585484) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1126020867820175514) (lf 6789095450437302304780) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 136905641238713) (lf 103365233393696) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 172037) (lf 3506477) (lf 103365904941104) (lf 172037)) (node (lf 1026915284316102788) (lf 981896874993221660) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1026930679425286276) (lf 1022418280012775438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930430971941) (lf 828740400520101902) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 918828891648401540) (lf 3490139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068532857727317475340) (lf 8265123216608507674654) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990904631520952460) (lf 124809065988128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056429) (lf 990873288056242196) (lf 2056429) (lf 2056429))) (node (node (lf 118209782161559) (lf 117656804573212) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 1008923970718318644) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 124807723745348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 792716003158392854) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 119852807913477) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 123159127523406) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 990868890009731084) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020088513050675347548) (lf 891813885987192864) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 335877) (lf 3359035) (lf 103366441697336) (lf 335877)) (node (lf 8486322024707362447494) (lf 1135026961187029020) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1646665) (lf 1130504671472320532) (lf 1646665) (lf 1646665)) (node (lf 65428391796839) (lf 7010591488410552565774) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7600842271574514024582) (lf 3457383) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488486540) (lf 8412634126500250615852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855776895174) (lf 124807187578918) (lf 130855776895174) (lf 130855776895174)) (node (lf 8389500973) (lf 7010591491709087449108) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 819741997224148999) (lf 3825410069) (lf 3825410069)) (node (lf 65425170161703) (lf 9150512902146787754038) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882133) (lf 138003474006108) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 891797393312579610) (lf 7852564565) (lf 7852564565))) (node (node (lf 52231030431771) (lf 1026943867054456839) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 16643981396) (lf 4228341791) (lf 4228341791)) (node (lf 138553499295948) (lf 8117396131735627300876) (lf 138553499295948) (lf 138553499295948)) (node (lf 3416479) (lf 990896377800671264) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646745) (lf 3457357) (lf 990896384243367998) (lf 1646745)) (node (lf 15637749927) (lf 8412499010814847860766) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 137998776270870) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 891790797853736974) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 1008901980485484590) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933443) (lf 1130507972423172152) (lf 5704933443) (lf 5704933443)) (node (lf 1958119) (lf 855765299369590804) (lf 1958119) (lf 1958119))) (node (node (lf 50031738740763) (lf 1135002772669693998) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 117660227125306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570648) (lf 7969660049559096819724) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130743) (lf 855787293628678170) (lf 16712130743) (lf 16712130743))) (node (node (lf 18144022470673) (lf 783713199668314140) (lf 18144022470673) (lf 18144022470673)) (node (lf 105015575691422) (lf 138553095848026) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338137) (lf 882782499087351820) (lf 6510338137) (lf 6510338137)) (node (lf 3326223) (lf 6789149506826970382372) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3359011) (lf 882808892198256678) (lf 1138823)) (node (lf 55528894308389) (lf 1026920777309929500) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1022421578413490188) (lf 1613893) (lf 1613893)) (node (lf 1843416) (lf 7010438366023221690382) (lf 1843416) (lf 1843416))) (node (node (lf 42333143965709) (lf 3424599) (lf 972881979425620030) (lf 42333143965709)) (node (lf 12550791339) (lf 9298077834343338311710) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 101161713991712) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150634525732254580904) (lf 693635711844433940) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83572884127876) (lf 95666437472284) (lf 83572884127876) (lf 83572884127876)) (node (lf 11879686313) (lf 1135007169977434164) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 124809335242844) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811091) (lf 855766396733489174) (lf 811091) (lf 811091))) (node (node (lf 51129505521691) (lf 12483354682) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751532957909018) (lf 8265123241897275113548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555817045) (lf 693631313797922828) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121531563521933496) (lf 828759092217905184) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1220741) (lf 3244337) (lf 7305793455477668479024) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 1135019264605519900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 1130507969604599822) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 78070694543374) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370651179753903570950) (lf 3277151) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460059301) (lf 123155906297886) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097415308) (lf 16845094944) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056431) (lf 7010501419716539875348) (lf 2056431) (lf 2056431))) (node (node (lf 118209782210711) (lf 125353251864604) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638464533) (lf 1026943867054456884) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 124807857963078) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 828744801116946454) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 688135) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224218816401005428890) (lf 138552290541646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718556749) (lf 6789149493632830849036) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054703804) (lf 101161378447392) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1187975) (lf 3506491) (lf 1044938479991849016) (lf 1187975)) (node (lf 3288670247) (lf 1135030259721961500) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1130507970007253012) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 891816089842401294) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3342697) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 1116987273641623596) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 1130512369261789222) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1941709) (lf 828743701605318676) (lf 1941709) (lf 1941709))) (node (node (lf 5973155865) (lf 1008893187010068510) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 103971162662587912732344344) (lf 7010402336126691033100) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712114405) (lf 84668703834138) (lf 16712114405) (lf 16712114405))) (node (node (lf 52231030431759) (lf 15301640197) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148527) (lf 8486511197877514797142) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 882808890453426188) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178761) (lf 990899676335603744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006739467) (lf 3457359) (lf 990899682778251332) (lf 1006739467)) (node (lf 12416589993) (lf 1008893184392462366) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 124804904779802) (lf 6107521035) (lf 6107521035)) (node (lf 66527500738633) (lf 990869989656068110) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 131404458745999) (lf 112161863598126) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586579) (lf 124806918438968) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 81370169344020) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590957989897410068490) (lf 11678048302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (node (lf 52233044189211) (lf 5682272791614206427148) (lf 52233044189211) (lf 52233044189211)) (node (lf 2039929) (lf 8117423161029972967450) (lf 2039929) (lf 2039929))) (node (node (lf 2214830105) (lf 918821190502694940) (lf 2214830105) (lf 2214830105)) (node (lf 4228259873) (lf 138553498501216) (lf 4228259873) (lf 4228259873)) (node (lf 6510338081) (lf 972854491634925580) (lf 6510338081) (lf 6510338081)) (node (lf 3227927) (lf 792723699739787300) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 972868784883367974) (lf 1204363)) (node (lf 95119098552483) (lf 981886979388424220) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530505183301) (lf 124803965648908) (lf 55530505183301) (lf 55530505183301)) (node (lf 811075) (lf 693632410088325134) (lf 811075) (lf 811075))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 8560181070686570725444) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 963857187447930910) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 16845864992) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 738671705165398036) (lf 892971) (lf 892971))) (node (node (lf 1237015) (lf 9060122652) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 13690830900) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721043) (lf 124807321092158) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023669) (lf 990874387567869974) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 13690830853) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559987) (lf 123158993305676) (lf 105016045559987) (lf 105016045559987)) (node (lf 51133398294605) (lf 738667307118886924) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056315) (lf 891809487940616224) (lf 2056315) (lf 2056315)))) (node (node (node (lf 188423) (lf 3473717) (lf 891809489551409200) (lf 188423)) (node (lf 127005875314855) (lf 123151745450012) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486173379) (lf 1044959917650018318) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 7010501416418004992014) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198713999) (lf 3375461) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318390243469) (lf 136350046027806) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271347279) (lf 1130504672546062372) (lf 61029271347279) (lf 61029271347279)) (node (lf 1859755) (lf 846767999343181844) (lf 1859755) (lf 1859755))) (node (node (lf 7896026205551489900678) (lf 138547525812252) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363716796102272647188) (lf 1117018059967332404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 972895731106496662) (lf 138001997611078) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007157) (lf 8117423158830949711894) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121423) (lf 14362001415) (lf 34636831121423) (lf 34636831121423)) (node (lf 138551150198956) (lf 1117012562409111636) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890977997) (lf 7305703363693911605260) (lf 123709890977997) (lf 123709890977997)) (node (lf 1024121) (lf 118759872987168) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1187973) (lf 3440961) (lf 855785090578890808) (lf 1187973)) (node (lf 3825541157) (lf 15301640220) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 137998642053140) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 7231979438893234110478) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3539307) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 117659287601196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 124807187660848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676909) (lf 972880883537870868) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393365) (lf 10604306462) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 666609712812425228) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147495) (lf 8117360110635189665818) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014032031895) (lf 15435874309) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911309487) (lf 136353804124246) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938719) (lf 990895281510514700) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293449) (lf 118753162035232) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597722763) (lf 3244369) (lf 120958896275536) (lf 9597722763)) (node (lf 3154485291) (lf 819741999237611550) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 124807187480602) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 7010438369321756573716) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 8265105211006091182126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 990893081346408504) (lf 14698569923) (lf 14698569923)) (node (lf 15973843176) (lf 8560280123490093989908) (lf 15973843176) (lf 15973843176))) (node (node (lf 120407194820747) (lf 425989) (lf 120407194820747) (lf 120407194820747)) (node (lf 66524279136281) (lf 126456320278586) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584816600607743361050) (lf 846759202713157644) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121032793) (lf 990876586725834778) (lf 8121032793) (lf 8121032793))) (node (node (lf 2617548835) (lf 10603446300) (lf 2617548835) (lf 2617548835)) (node (lf 466993) (lf 136354877866086) (lf 466993) (lf 466993)) (node (lf 6510321745) (lf 6493920524759159963662) (lf 6510321745) (lf 6510321745)) (node (lf 3375389) (lf 8560118002699601379364) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155659) (lf 3408159) (lf 7305703377987562766374) (lf 155659)) (node (lf 12013838499) (lf 11677319196) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 124803965255692) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 8117234003248553295886) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476787339) (lf 3391829) (lf 8117450202418946539582) (lf 11476787339)) (node (lf 3959775267) (lf 837756397747126302) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1130524463084568602) (lf 14698504331) (lf 14698504331)) (node (lf 16712016101) (lf 8559964871516177481748) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 3288719377) (lf 125356003328046) (lf 3288719377) (lf 3288719377)) (node (lf 51133264076869) (lf 138001461510206) (lf 51133264076869) (lf 51133264076869)) (node (lf 15839592624) (lf 7010456384819777716246) (lf 15839592624) (lf 15839592624))) (node (node (lf 981871590588432522) (lf 12214902838) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 101717040758936) (lf 981896874993287244) (lf 101717040758936) (lf 101717040758936)) (node (lf 120410684874907) (lf 8559964867118130970636) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 855774093314916384) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597603) (lf 3391789) (lf 8117396151526836600880) (lf 1597603)) (node (lf 8412490009117514285188) (lf 12482723868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 124804099473422) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 738668406630514702) (lf 1859747) (lf 1859747))) (node (node (lf 918813498284261508) (lf 3391835) (lf 120952588042320) (lf 918813498284261508)) (node (lf 11068262641749675245580) (lf 9150548917749667250206) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 138001997414432) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 882786895388737556) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118207768879251) (lf 113258757996572) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 125351037141044) (lf 12550856883) (lf 12550856883)) (node (lf 65426915254295) (lf 1044959920871243838) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056439) (lf 7305658333195195957270) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875817996) (lf 1135020364855738446) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 103916399583387) (lf 13825114190) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 882782497342226444) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056411) (lf 103366441500704) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1368199) (lf 3424567) (lf 855787295641944120) (lf 1368199)) (node (lf 6715398561535624495238) (lf 14362001436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 828743701940862996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 792711605111881742) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600770206283894702214) (lf 3359079) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 9297978762848117375020) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644899552838074382) (lf 124805576261668) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 8117360107336654782484) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 774706006386376734) (lf 3825410071) (lf 3825410071)) (node (lf 65425170178103) (lf 16912449588) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777753) (lf 990910671921840216) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 828746997589868570) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915351) (lf 14630821978) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564735) (lf 15033172052) (lf 1564735) (lf 1564735)) (node (lf 138553499295962) (lf 7010591487311040937996) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227907) (lf 891817184522125344) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384593) (lf 3342661) (lf 8560280143281303289912) (lf 1384593)) (node (lf 11342766245) (lf 94568603549726) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 137998775877654) (lf 14564270277) (lf 14564270277)) (node (lf 9076843046387410583718) (lf 7305793436785970806798) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456911) (lf 3424627) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 9298276000423524368428) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 103366442049592) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 855765298430066708) (lf 7449927759) (lf 7449927759))) (node (node (lf 32437673631771) (lf 11543085063) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 112162668904506) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930329) (lf 7010429357724455305228) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 7969822186842263846938) (lf 7986667575) (lf 7986667575))) (node (node (lf 104464276209806) (lf 16912449541) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015844192430) (lf 125358956118106) (lf 105015844192430) (lf 105015844192430)) (node (lf 1843297) (lf 8117423153333391573004) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 120952588042272) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 7231952430489609371686) (lf 1204357)) (node (lf 55528357404707) (lf 125351036878876) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 1022418279878557708) (lf 14161600707) (lf 14161600707)) (node (lf 15101296856) (lf 6124994650483552600078) (lf 15101296856) (lf 15101296856))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 972881979022901310) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 102265185058846) (lf 12550774955) (lf 12550774955)) (node (lf 51132458688581) (lf 124805710135328) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899561) (lf 846761402273316884) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 927841584031383604) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 16845865040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974947) (lf 792716001010778134) (lf 974947) (lf 974947))) (node (node (lf 8043618172539877081226) (lf 981886979388424197) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136351858360472) (lf 13690896460) (lf 136351858360472) (lf 136351858360472)) (node (lf 9224362949183415074970) (lf 846761401736445964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641107641) (lf 91264834125856) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 303109) (lf 3522861) (lf 855780691592855600) (lf 303109)) (node (lf 1368103) (lf 1008918473160097820) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1130504671069667342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 103363622731790) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 11068532859376786243596) (lf 9150566932148176764958) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062962225558880396) (lf 138003205521440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941707) (lf 81370168950804) (lf 1941707) (lf 1941707))) (node (node (lf 100615985488019) (lf 119852807454725) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 14362001460) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 138001863278660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 792716004097916950) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454295) (lf 123154362794068) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029098) (lf 125358150811726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057741) (lf 76972122439692) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664395965) (lf 101160438923296) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 598021) (lf 3391803) (lf 972880885953790008) (lf 598021)) (node (lf 8486322024707295297670) (lf 14630469660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 124807187431444) (lf 5436416071) (lf 5436416071)) (node (lf 65427989127207) (lf 8117396132835138928654) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1187857) (lf 3506535) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 138001327112230) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315497005) (lf 828743700665794580) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 927828393717252126) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 113261912113206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 5460875833932270125068) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852564533) (lf 84667764310042) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696838159) (lf 15033475168) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 16912449620) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 828739303558807564) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 104459913379872) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646761) (lf 3490125) (lf 104466221875262) (lf 1646761)) (node (lf 11879653541) (lf 95668115193886) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1022435872735952918) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498697) (lf 972855590743834638) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904807) (lf 11677368366) (lf 105015105904807) (lf 105015105904807)) (node (lf 5704933395) (lf 1022424879901212728) (lf 5704933395) (lf 5704933395)) (node (lf 1958095) (lf 8560145015501272629268) (lf 1958095) (lf 1958095))) (node (node (lf 50031738707987) (lf 11677319173) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 8265123232001670463546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018962432152) (lf 8117234002149041668108) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 990895282450038810) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846493) (lf 86864908501020) (lf 2214846493) (lf 2214846493)) (node (lf 4228325425) (lf 125359358771296) (lf 4228325425) (lf 4228325425)) (node (lf 53332690018337) (lf 990868890010124300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 8560036937906308562980) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3424547) (lf 990895283255345190) (lf 1204359)) (node (lf 55528894341157) (lf 1116992771199516700) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 1022424876948422668) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101296856) (lf 7305586271203111387150) (lf 15101296856) (lf 15101296856))) (node (node (lf 42334217707533) (lf 3473751) (lf 1044939574134685758) (lf 42334217707533)) (node (lf 11745452171) (lf 112160789856286) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 124806918242336) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 7969687075554907602964) (lf 909421) (lf 909421))) (node (node (lf 83572884127876) (lf 95666571690012) (lf 83572884127876) (lf 83572884127876)) (node (lf 11879686289) (lf 12214255668) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 138003474776156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 882787994900365334) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 112155823800325) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957843482) (lf 9298140910026889052236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555817037) (lf 7969687071156861091852) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521802424) (lf 103365904564256) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1351813) (lf 3375413) (lf 882802289357127728) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 13690830876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687948871) (lf 1022425976594284558) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 972855590743441422) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81605370723245044590043142) (lf 3318163) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 95119232770189) (lf 9298185920734395400222) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 127558583386144) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 7231862348601457147924) (lf 1958091) (lf 1958091))) (node (node (lf 6715326495144419672198) (lf 125353386082332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363716797751741530148) (lf 1035951066443415604) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311441649815) (lf 138001997496390) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 855787293360242710) (lf 1859763) (lf 1859763))) (node (node (lf 18144022421519) (lf 1106004) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227823600260169882) (lf 1008923970718318676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 846767998806310924) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054572732) (lf 104466221613088) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253511) (lf 3522875) (lf 7231979461982978293816) (lf 1253511)) (node (lf 3825541159) (lf 15033171996) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1022424877485293588) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 103363623125006) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3359083) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994319) (lf 11543412780) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523156041) (lf 137999850012710) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941677) (lf 855787293226024980) (lf 1941677) (lf 1941677))) (node (node (lf 10268893333) (lf 1035914784774340638) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048137830297584074776) (lf 639588118269378572) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549861) (lf 6789194537325686030362) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550798358) (lf 15301910628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576148511) (lf 123159664394326) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001951) (lf 891816089708183564) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 107758448312352) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1812045835) (lf 3490127) (lf 990900782289879110) (lf 1812045835)) (node (lf 15637815465) (lf 1116979577059967006) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 137999044313114) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757367775272) (lf 675621310113693716) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 113261375242286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 138001057972280) (lf 14698602707) (lf 14698602707)) (node (lf 16040714415) (lf 8117540251321749930004) (lf 16040714415) (lf 16040714415))) (node (node (lf 102815008776339) (lf 5637570565) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825655861) (lf 123157785346106) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961290) (lf 675616912067182604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440295513) (lf 855768597904474138) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214830097) (lf 1008893184392282140) (lf 2214830097) (lf 2214830097)) (node (lf 516145) (lf 126459138850916) (lf 516145) (lf 516145)) (node (lf 53332555800657) (lf 990868890144440332) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277079) (lf 792723700679311396) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 846777896827027504) (lf 1335435)) (node (lf 125905424130211) (lf 1008908577555300380) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042054213) (lf 1022435872064864268) (lf 55531042054213) (lf 55531042054213)) (node (lf 811043) (lf 846761401870663694) (lf 811043) (lf 811043))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 107758448410692) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1008893184392724510) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 124807320944672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 792714901499150356) (lf 909355) (lf 909355))) (node (node (lf 47832447049751) (lf 102258473926661) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 1008919572671742004) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 138001460625470) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 82469680578582) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521685) (lf 13691297868) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559979) (lf 125358016593996) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605909) (lf 792710503452639244) (lf 68725718605909) (lf 68725718605909)) (node (lf 1024123) (lf 96762392346656) (lf 1024123) (lf 1024123)))) (node (node (node (lf 319495) (lf 3506485) (lf 972874282441506864) (lf 319495)) (node (lf 100617059360931) (lf 136347495596060) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 124804502126612) (lf 127008023044291) (lf 127008023044291)) (node (lf 134706081079461) (lf 6789194530728616263694) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 113810124955787) (lf 3424613) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915728511117) (lf 138549069316126) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 124807187562532) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056395) (lf 7010555462912068419604) (lf 2056395) (lf 2056395))) (node (node (lf 7896026205551422750854) (lf 229381) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363716797751741415444) (lf 15301640244) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108004270019068054) (lf 124809065988176) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389599349) (lf 855766398881218582) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165839) (lf 14362402902) (lf 52229017165839) (lf 52229017165839)) (node (lf 16912982202) (lf 1135026961187029076) (lf 16912982202) (lf 16912982202)) (node (lf 139103322218715) (lf 792710505600253964) (lf 139103322218715) (lf 139103322218715)) (node (lf 1024097) (lf 120958896275488) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1253509) (lf 3473729) (lf 8117450199120411656248) (lf 1253509)) (node (lf 7046766629) (lf 15435874332) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1022435872601735188) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 7305766415188206534670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169870) (lf 119858310889516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396576851988690042896) (lf 1130511270421233712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484301) (lf 990895282047385620) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877013) (lf 94563637493765) (lf 14563877013) (lf 14563877013)) (node (lf 135802102669463) (lf 126456051843126) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509721) (lf 6051198665889813790732) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147479) (lf 792718203121172506) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014032031887) (lf 15436128358) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911309471) (lf 138552827412566) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909873183) (lf 103363489021964) (lf 52232909873183) (lf 52232909873183)) (node (lf 3326217) (lf 120952453726240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403029131) (lf 3260753) (lf 12617236560) (lf 10403029131)) (node (lf 3020251171) (lf 8412535039611866890270) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 138001327013914) (lf 13893198019) (lf 13893198019)) (node (lf 16712016103) (lf 7305586274501646270484) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 117659421818926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 124806918553656) (lf 14698569875) (lf 14698569875)) (node (lf 130857723297968) (lf 693636808134836246) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 120409073901723) (lf 1089588) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 136351925076026) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825607806998102042) (lf 7010438364923710062604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 8560280126788628873242) (lf 8121032761) (lf 8121032761))) (node (node (lf 2885984291) (lf 11543085084) (lf 2885984291) (lf 2885984291)) (node (lf 466977) (lf 138553901154406) (lf 466977) (lf 466977)) (node (lf 53332555735073) (lf 6789068429939049660430) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440925) (lf 855787294299766820) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x334e8f9867f0d26478c8f787270e3e47e43cb86290f5227ac9018cd300e20c5c8ff4cd3961a2ffc3d48b8100ca0e1488c8b6507ce0f2c66952038f5218a418791ff95d60ef41168b47042e33028fcd1f30d2647fc8fc8bf4a4030f545b251f98f4e2fb435f86b523f217442e78bb517be1334268856301ce44428ffd1ef23e61a4c4f587a717da1e4435f86b50ace15740388bdf01ce13448ff85db176921ee43d88ff91fe1f828ffcd0107fe32d28fec0e700e147ee038831307cd47de2b191f6a3f335143048cb4a3ef01c42b5831307ce0fac8fac13506dd47ce35a86fc99a708cc66951e38d6a478c8f8c6870df947be35a91ed8d221bf28f1d1e317f61ad48f486fd23d71e4430a51e3a3c633a41ff8c9ca3d31efc5f751e7882a143a8f2c3170779478e3d483bea3c31ea41f3824d19a54466023910904920e140089118a3bb47743ec51df913e4776477887ca3b7010c180481b91de206a4ecc9d713b201c28ecc16100e1062e398872723b106260c5801d031147662ae853ea3af0a041cb51d5861e1bc417e51d3872e215c2bf51d189ee103c22151cf86e60dac07d815902714736197832d22cd215e42b8863115d225647a889490ef22ec43b51058f4605ac2d29104a397218c42b51c99092233647088cca2931a9c8a48852a38f110433051c1a1d224028a2c7a307924512881c7a3079a05b48e083950d4a440a8e2c4f10b9e15da8e1c7a302da174c2bd51c1879a42d28dbc7a9236d46fe8af86c28caf186c32b51bd81ce031a8ddc6bb0e6a163a8dcc4370ca546de1d787250f6946d636987b4a1cf16c4367809921cd46ce0ca819f1d2146c613a838ea35f026421084a2a35b11dc255516d88d201c2859c7a9215e0ed4859832d065e45b23fcc8fd0ff11f6e3ed8050a15f1ea43608299053642ba296c4f10a5946ae32e8694a35304a403847d38fa620928d3c6d50df946963788702a347236435351a18dae12048bd519f8b7e1edc3918588a33b10dc73651698f521ce4196832f22d21642481c4fd00511f363e68902a3370c9c8a95199852a1b0a8cbd1670d85465606184d0a327243c45250e58f52060c24390e523231ea414d81830769463e22090aaa31b1b4c8c5c6ef0df946260598e3aa30f1bbc88e518581f604fa8a3c7a9064e451a2b6c7a9064e0f7c1d845698ad201b42b65183887613328c0c0bb063145fe13b8318a2a31ea48a845438ee604d41b9453d8a861cac29e517d8dde13328bdc6ef0d8545e6241847f005145de31186f308821dbc334517588ee456a8b9c26d04ce19128b8c6230c4e092246bc7d311ae1a9a8b7c7ad0d4e240448788d6a24721bc45d882c915b1b5c89182c9061e09223e8c7d11159229e48288a6a2db121c8b4516b811a06048b4c4850051459e23e8479005145960128186a2c702342088103005145861dc86e10591457e312862700514576484886d91c221b2869c5c321a5456e371911ca2b313ac2ce8576a2af18843ab86d90c894556061829507c20bf28a9c773026a0db28a8c17f0715232e47a88ca8caf10dc32b514f82da3d528a6c8cd11c2225a8a5c6a71156452647088d8a28f0f7c1d7514586420e4a8a1c4e90a5544fe35986a9227d450627b8773026a151289fc7570c8944f6452890f10d144ee0b0838ea27322944878900906723844195137819a032c00e806502711f6e46f87daa26b101c2225133806e099c1018228a2630d641c3512f808e09a41728246814b00cc15f80a48fdf1fbc896c8ff101944ae27b858a81f303e407b873a823700d408d50ab8ee242aa894c03502ba01c2889c65d08ca444a893c203044d4496024840d08ee110a891c26904ce0b22890cca5089e32a2177c2ef0756082414e511f88c212aa88ec7a9051e1b0a88dc4770d85096e12a825b1f01444e0239112a233011c1358070822b03d40ae8114a22f0a2c371911588f61b0a889c24b004e111a888c04908ca01c2887c0f50229443601980a4903323fc40c510b84ce011c101824aa213011c134824c909f213c4828806a20f1e7c42688550fa61f4448088ad0af215ec385869b0f5907661ec80b303b144161cc91038e3215f2880c28f059e0b241da807f01d2029a87fc2170f9d43f63d286d90eae1ed287cd0f90f5a240487dc7d3109a238c1c986a30e3543e634c869d0e360e4c87bc8e711ea214287ac0f3023143363d390cc8f9f16dc210874d0132186431a88bf0f9e431e414886b218e1a9425150f380ca15aa878c86f0d4e1f4446d50ef89d2152429550ed8dee1352875c17902fa00a285fc4f70f4e42fc2c88485088943a6487884ca1cf136423784a0a1cb1ce42c850ada15a1642871c43b005143868348dd3092e41aa863c6cf218d430e30c874f0d92430a86fc1350a7d43760f282e903c5436e3108642a1b31dcc39d50d78f4e11ec2c750d58f4a1b7c23d87bb0e46163a869c6df0f714346233879283af047c0eb50cf8f4e13dc866c4810b11432e3d390bea193241442750c781320ab2862c31f0725430e10b8634a1831fa447e8878a17f12041c5c4f70b210e261c5806b071142f61908398a1770c9c196824aa1731e84275859f0aed42de20384610eaa10b285ac7a102da0e5a859c58f0e720ed2858c099034d42be2c790ad89fa13fc01450ab8c461bd41228668a153175423784370989) (ReplayFast.packedGroup 6 0x1b1430c89c7133e26cc2d184210f5a1fcc31844e191c223020c5d1ef23e61ad438191e319a6231c3f6818b0c52227c0d68693195619fc3d487bf09c20fcc64c8c9d0f221fa40388159070a319c1de830f223232441a5861516b513863df81ad0d261ea46508c2f0f221fa40388159070a319c61983e7007a30a416880d7016e430427047e9819e03a407384e1181230a443c8075007623f43f480b4985f1c7c39387a90f2e327461791e500e130be3df87a70ace2f8c5e3859f0b8e32c244fc7ed03161c7c39391ef23e61a4c35a870323c6334c46387330f521efc44f8ca1185e0fa41f5879706260b94038815b06dd227e3498cab0cfe1e9c3d483f3193232743c88caf08b6313461480d709c621e447e87e918aa2a3c0e4889e98ab00ec1e683cb016d31363d387a901ce01c40ac838518ce0ef41879119018a3244042834b18ee2a0c5ac816d169130e63d482e907d5227e0c48c768fdb478c8f98cd3118e1ad4381874723de1fb41ff889e8fdb062c38f872723de47cc34986b50e06478c66988c70cfe18a43f6879698671ea417483e689c3138c270845b089e11542458d391a62101c21547ed8f521efc1fc8c3905a20c4c187807102b20ef46878d1318d2341c070845b007a30bc17484e3035a30cc44180b710b21fb261cc7a91872039c0389129063205041c283e723c234846838d1f18aa00fc22d82bb01c200b42718cc310fa094c3ecc8ef0fb2014261cc7a9187201c41c283e7077e341a409c88303f621644094c398f520c5c6268c39077a343a61cc03b062e1ea461c83bd1a0d313618b87a918d530e618b80cf00ca1ea48fd8357045a0ef46678d131982094c22d8153005e30ae2718999a3ba014244fc67f0d261ea43c8889f00e20c5c1e08ce8913f33dc30480650ac6056c2b3815f178e227c18c8c4d0f4e1e743d483f917ae2fc45bb8be319d213c43b1859f057643e465e83331675227e67b86090f4e1e7439987270f520fe45eb8bf116ee2f8c67684f10ec6167c17290f906de0c845ad47f3917e23d4483418b896e47bc8f986b50e06478c66988c70cfe1e9c3d4889f088a11240108025133232ac3f9818f237a320c61c81b11a8a17d40c547f38cfe44d4697871f0e4e1a4c65584490a36111401387330f521dd40d68c2b186a335c01f8cd50f2e35040a9860708ae155c44d88fd0fe633cc8fd812b02ba31b490b8c5c99e70d041ac812518d9335634987910aba47da61ac2e5049130ae65583f91a3d308e29b81e8933347bc25b91f30cfe478c66988c7113e111401084490d6a1c0c34987310e4e266407391bd00e2158c095853e933347bc8f9869319a61ad438191e3118e227c25b867f089211140108025133218246118c2b031530be1f583e906260e140384c2ba3de478c8f98cd30d6a1c0c463889f0d2612dc33f8449133230bc39386930e621ea46158c350a7e07741fc8d24986b1e441ff8d00985f12dc33f8449088a00840128c230c121c9c34987310f5212fc0c58c2b186a14fc3c883ff185d30d60ee83f9186930ae0f181e7025604d48fd418b831614dc30a8ab48317062c55a4c238f4e1ea40d6818f184612fc0da8c24984730ec0d88c88933332d439887270e3e12fc61187970a7e05644cc4c238ac626668fe8c28913f478c8f98cd3118e1ad4381869323de1c9c38f889f13321e5c61184b9185632d2653c89b18e323f43f94c2b8e4e1c7c3cb8c23097212ec22787a90c1230ac18b80e718d70f046194c2b8e4e1c7c3cb807102b20e146158d490e4e1c7c3cb807102b2050489487a90eea31ac2ab8525077e31a2635c0410f52226c47e87f3077e31446348525242d30ae3d481ad07d231c40dc8d24984701043d487751a8232ac22881530c0e308c038912902b20e1462e8c6d0a4a155c44d88fd0fe6485c0d681b903760fa46924c2381ce30e42618d44933319fc34987911332158c03880e72442308c25d83ff185126664cc8cf718470ffc65549998972266465a4c1b8ace01c24ccc4b70c1248542b3807101ce0ffc910489fa3e6227c3c88cf307fe329a44fcd3723c647cc66988c70d6a1c0c349862923de1cc4393871f0eea1e5c69c860308b6329c07081531332146c2a0855702b2227c03888ef01d221f460d84e5092e122c2188d2a933312dc30a8d3c918f1ad43a386c50cfe19ac30c879d0e621c9c35f8045008601242678c230f2215044d589e10dce26fc21b8d371a721d8c8dc88c7121e22f448086310f5a10542c984950a0e12ac4cc48e5920a239438d4c238d7e010c35a8049099e011c02287330e4e0dbc4c48c2b18da308c63584bb135530ae35f80430d6a012426789ab19aa011c02192210692335c25d8c2aa44333dc25d8c2e99ab01240238cf306923352907c1fb23f347e43fa4d3da41e34f290fc4570ab14876028809b11fe1f5a5c4c5991711486e5dd85b5172948662d78b989713168c2cf8b88a42f03b40915215975a2f5c909c43717e1483e9079211a422173c2e88ba8a4232eb42ed8bd6a41f1e9c5f187a7241b2f4c2ea8baa99a71ad46698702a417482c5cdd20d173616745e2520d8b2a165c5c6520b97c22e5c2d48bbea25b056c09b47e1a25a1f82904c18d03c5481e1e58b0c908f23d442352058e9e239e47a88e70e3520e64828838a40723bc44f51ff91fa1fa28fcc8ef101d)) (q (ReplayFast.packedGroup 6 0xffc7d14f43862e23026f3c3fd08023ed26cec3851b3936e61c2812d06dd190e3aa90d10c85343e1ff84011b72064c7ab479b8ed614fc39187968f331e6438e879a9837379c775819d1f992e362b28c1a946b343c51a8b8d0b422e5a6ccc191033a3662791c15b02b21e5a777c72d0e4a3ac63c9879502c20e1a71ec5670c29389e3778deb88ee13426f1c5630a7936ce697802301f609241b94d9d870601c26a4cd49033e06846b84d499df606746fb4d418eda1a4c1c187949a7b3e2475783351f6934e66d28ea503463f3269bce65212212ec8464d319f8e38c425d8fc89a5f011402383729a27005400b81869a1f343c2db85a5177d343e520859d14992ace55981ef03e62952559cab303f227ea684c76d070a04a41b64ced8dde47b2426c61b0dd21d9411986548fa71f4c4264ccf8e4614cc3cb4cc38e8e1b1430c879f117a20dc4808635067a14343d6484b8c4632ba029c05312fd161e0f78ea280a727a42c38053197a00e43ce89d70e961e7c362899312ca212c18f821705020fcc1fb83370552258641e882b91c220aa425c99312ca0c7c10b8281072621344878825106e0aa41fe833680a727a42c38cbd00be01840c5829510960e1c02989610e5a330a4b0c0390f3a275c2c38295197a062c02f8061070e261c4b28c1d198619ac392879480a732f401c879d07c225843b589d7001e017c0298137006e261c4b2895b13760ddc10b811f1e45258665e80390f3a275c007805f00a604dc01b898712ca256c1bb8217183a3c8c335811f0f7e1e644dd855d139d212e2c38295197a062c667458792fe25c42c3884b077e1acc35e805d006a00cc01b803900c2342462782cf19da0c6437f8cdd0f220c14688850b12c1341e23990b89097212c4bf48d983de30fc603819718e9212e2c388d90c46212a676c035006e313c65f833519c923662c3818b00a601848b887290d661aec35e87370c46004c03189df12e225046768373076e23641e9895b0a86076c0bf89bb088e271c26a89a90bb610dc69d4ced87be256c4d98035128207bc0888c3e8b0f161c4bf48d18dde1bfa44fcf451d3e065c6cf44d38dde134a2c3c05300c200442c38247195e212e01c879d00be01841c380530022091c4c3897113ae277c1e7831d06ee186437487650466227c1a7866b1096195443188d099d30a148a24cd7850a4312657c67f0ed21fb2617c2b10d85302633f88c68b0f00e43ce858713ad21d6452822f06060b722c3c58710e923063778702914b19fc37686fe90eb01740308319006e25c44b28305042e0f147f84587831627a42c3887512e2264c1e586c50c321d2c3cf897113260a1418f8393109a243c45e8837120218d419e87ad0a1a26ca43ac76d0e9600cc01b828f059e21d419383b70d8a18643cf8053002200dc0308971128222941e9895b02fe271c2d387ad1212238446086330cd63024463824898130dcc0ed8c0905b60fe47c048a5806a00cc01b8cec90eb0f7c1d08035006600dc4a08ce912b5161e4f4818b195e161c66b867f13bd192e47088748b0f1d2c2c389711326192c1e58c2f0cd6341a325c6c50c321e7c01c897113260f2c6878d07056218bc834458780c2014c008864b04921b143b6879f006600dc193828f076e0dac1658165128222943c686f90e764474273858708da271c2d387ad227215f2452c165064e1b143cf89711282344c1e9895b0a8605fc4dd89c709e2169c3d68901121e22942bc857d0bb611b48c389a89a2700d40198d130c5e34ae7778deb033a3f42689c035006600e47728fc5033a378a657ccaf0cfe277c657866b078e27a46898d069a4334846d181971e9134860c8819d1b1d341e36286190e961e7c01980391326341c4b88285063e0e4c236884d121e22f448086310f5a164c24784b3133d344e02e8033001a014c01b828f07be0b3c062895b074225040f78d13006a347e7448dfb03963aba689c111136532be6578cd7918e277a657ccaf19ae0efc6894d0f806600e4683846d0d861bbc4d484af1a1d344e01a80331f863b8c6f0819d1281335e1ef80351366256c4a0811103de3ac2657c62f195e018402980110c9609243b680130072018c0c583bf202a335c32887930f2a41cc1a984470a6314c439d4d0f88de267a683c99312e20a1418f83930dd2452266bc7230c96017c0298013007201840318fb9202a0ffc328904920e61e3c898853f088d32be31783df006a00e44ad8941136607bc0888ea6983b085c66b4c15842e32ba46cc0350066314c60a819d193d1236363874f0c321e8c142831f07262134429890f11c222f446c86310d4e12442468c1c9a030c7c19b4cf786621cea679d1c918d933b675a8f87033a36ca674c1ef1b3a3a740cb8f4299af1b2430c874f063a0ddc3198cd5866e334e46088e11079333e19383dd19870f141d74cc18502451265ec033006e0c3c14582ca995f1d3c30c86c9060a09f43198c998552324645f88f5105131b618e8377069d31ae35c870298d320cc4294c67877e0b3a62ed0f70e35315635986fc989b0c3c1e24c338de20a541ee8300985f00cc01b86ff0d720b2a604ce2707f238f2463c6ed0df9227e01b80391fda4044317900e8fdb1bb433147e98eda1e523cec6210eaa1a1c321418b831627a40c58033007247cc33591e30f4e1e7435f84af0e8e) (q (ReplayFast.packedGroup 6 0x1cec934c40b0851499e3a888e6a4cb13843185263803e0cc292cc67d0ccd45ce08881a48ccf198433386a90dea45cc92c8246a4c3081c112525f8222145c92ec7ad24b7223448552598406191292bc40708854956210850f093e21b444552538e8213c42a69230a44f170c913525188d61982341c5650d061e4a927c137003a0332295c54d0a551a3636c87570f65190e3468642884f1b6c21390daa49b0a54180524b8fa22192914c6d9245148c62109230a493021406252478ea647142358796a2df11bc8b7524581f6056409b5243804a1112920c1610ae1233e13a8386913311cc27888c9119e229c43b88990afe131c0e1852ea47f14ac91ec895115148ee12c87d8a473057408b5237852a0eba91ac085019948ce07c8116a2331b1c88c52318b3a467c45d522f8b86184a89cd1390f5948b636687aca45731c43e552298eae436a913c6df0f65489604280c6a4471abc3d9522181f6061290bc4770999237e2cb847111bd475e2cb91d6a42b18c48fec50f23f7223446151f78b8a1eca8f9c6df0b821eca47ac4d911e9479614291e4a3df12042df8588a3cb1eb48e08396a3c7192c45551e18dbe1ed28eec4f10b46475e2388576a3a716f42c4516f8f3e0a148b751cf84de08b28e2c7530f2946e627591a388e615da8cfc50f22b32224454513781f604da898c4f70b1144662108630a20b1b143d65101850a0e6a439c873112a14aa87cc0e7019543de13e88d4a1bf101c22350bf8f8a1f2a45dc471117542f60209118a15b1e8c8e950a98f5244026dcc79f21f136ce02190f69b330cac6d94cd788e24412667cd2f239d22b602388ac986b1e9c85646438c42190a487c763237124163d3919e91fb012485f47cf8d9e1f3a47ac6e7215123ce3b990de91df1dac6dc48ed8e56333a475c19f1b3123a63d18cd691c7011c61a48e18f46475a46fc7a1238923760ac913091b7011489b48bb8f4245621cbc7a3072d18c630c86308ca7186c329421b805e086a10cc02f0431108e0188422813f00ac04f409b8056026a04ec02b0139048e01e8122824b00f40924121807a048205ac03b016902de01d80b6846b00fc11a4237807e08da089c02d022522463d190bc8cab186c32a4827920a209a443c905110d205648788148fbb243c3ee487f921e2242421c90f10851f2646f87c88fcb237c3f247eb91be1faa431c8df10fd1f1e47787c6904323bc41047f591de1fd2420c863108120be431882e9013218c404480590c62012202c8bb0809226645d8898911b22ec446486f917621ba401c8bb1005235647091a2840323d410048bf91ea23ca41dc8f51075222647a888890cf23d445f485990b2219a469c85911a9220e42c8882916f22dc4694823916e208a40ec8b710391f1647e87c4916323f4458481f91fa207a38dc8ed0e352196475871a902f23a438d481591c61c6a353c8dd0d4d1f7e46d86a6880b21942024201902e08023eec815040101463ef80508faf1f7402847d58fae01423e5c7d500a1002e3e5800a8f931f2400547c78f8e002a8eac4210d8e1d342518091059e083431a43938f460e4a1cdc7a307350e563d1839487331e8c1cc47ad8f3e1eb22bdc7a10af515fe3d0857e8aef1e842bb45798f4215e22bec7a10af918ce30c86328c6b186431a50ff8d9e43fa808c0492021403e021900e9e871b5c7a1512d808a44b28dec04323791fb631187eca3a31b54460418b8f4a062a8e3c04923a146ee14591d4a36b1e948da40a581d202928b9c62122e544d60249134a2c30a3c8b051558dee45528c2c0452309434e3d290d287171e9c1c5512b8f4e44aa893c267224d0bbe04582ee822b00d408a511384da444a887c035221d091e02382468493011c124424b808e092a127c047049d111e024844688970124225444580921112221c049088511260248448849b011c1264227806e089a85dc047217516363d3858c8b171e9c2c543b78f520eda2c8c7a70b2116263d385888b1f1e9c2c750d58b8243523dbc7a50f6d02ae01980aa814f00cc053420b8c4e082a209c6250825046601a81188193010c06440cd80860332334c6230cd143d601a90f48273011409c413b808a04ea09fc045027d04f6022813c8197010c06540c580860312063c043018d02a601980a8815b00cc0564117806a045a09bc045026d191631086448c8f188432346678c46199a332c6230cc9198e31186628cc3188c3304225806e0892116c037045908a601b8228845700dc115442b807210aa214c039085110be01c842e885b00e42164431807210c21d7c7a9075d0ec63d483b087671ea41d943b58f520ed2324c6210c911eee3d287ba8f731e943dc47b58f4a1ed23d9c7a50f652dce3cf8b729f8f1e7c7e3479d8da21e7265ec6d7197946763d391baa2e3011c8b850b7807242da8a2c5e123391f163e2800aa233113c61550f7818a021c868c0890d85103e2238625081e1cea862cd771cee065c77f4d1d993e182468e507b8d7a0a6c14c873b20e713e427d8028a03f407c7dd86031f79407e304860720f5405680a8fa707fa3e5a80ac3ff0802407a808c40d0889403e04480c6995f188c1228cae96e71e843d18b729fe31d5431086450f2a09c47584fed8eaa1a1c3c94fd18d92085c1544543864e0f7c2a14fc78f422fb27c0c76b0dde188c33f91c69eaf) (ReplayFast.packedGroup 6 0x4ffc0ab812f022d500e1a083770712325aa00c7210dc21eca9ffc7290e6e188c313836d06de0f8c1244cc99992318c19a8d04a7fb057408d53fb833e06846024ce19a0a0fec67053f98e521cdc311862700d60584124836ea7ef05f40bc915ea7eb09c411453f38d661c0a9f8cc97191a0cd461f4cdb99b6324e64b83fd1925336e1ff840119b54fbe18786fea7db0c3c38153e987722ddc52b93e902ca05ac35d87350b222f8a9f5c279070d4fa639086e10f664fa463a8b3b063e4faa9f4cb3b063e4fa49f5d3eb07f24bd29f5c62117de2cec3a7885110764f9c1ff8338a7d3164c59d93e925ea0fcc64b811527ce30fa9f4c855100606949f3c111178d4f9645791cb07294f8e239857aa7c31d5c3dd51ab88ca46aa9efc6dd21b54f760ad853702754f6e0ad853727b3118c2b751ab84da46aa9ebc40708594f5624084d0a7a7080c11253d181d244329e7c3270ee20db29e6c32d05320eba9e5c64904e6436a9e4c13722a204ea9e3c6db084a19229e2c15f221d4f0e07484aea783011402181eaa77f05fc8b493b8a77b4edc1da53bb88f616f42c653b982fe4edc1db51698e7245a29dbc6c105320a6c61a53b588424e029d9c27104594ec63a992e6a75f1db41b6529fa3ba168c94f4707842e4e12382c7070d521c12487c61b121d46d63a991b4a75b073c71753aba52e22a29d4cf9f1f920fbc7d753a7823e3c7a9d2c065026d45a62c8848722d14e8e27b853aa74311043b7853aa73f090c1b7539d8eda4b5a9cdd15102fe1b041db539980fe0eca96bc7a925ad4e5e23d838aa72b05fc99f5393890213329c8c26f06314e3e1c08d00a71b0c9c1d7538b8cf6231a9c4c55f0c294e1e46b8824a70b4cec18e928ca707138445553818c62127c9bfc86f11854df6139822ca6f711a42185379863a205291cd2390f2d4dde32584c4a6eb0dd42a38796a6e70a041c953718ee21cea9b7c203048d4db6349805300e14dae3c587850e75049e011801d024e4c829b4c44708864494981536782764d9607f80fd0e754d8e03e80e5221a029c9a180c526a711dc37b9352a6c31bd417c535f82b614dc09c44b58d521adc25744ad896a1abc25644a989521294361481381c2204c26e535d86520e1a9adc32d05320ed29acc02b01ba1f2a32cc659099611129abc6b10d8212c288dc79108d61a54324879110b31b4434a47e788ca197436a911b0889108e21188590fcd4d56037806d070d2b6e232844895ab1aa435b84b095a72b542a9855115a52b5656a854915b54d4e37192c088a7114c3ec43718ee21bd4122866286d30dc43968368a6a3040403f83a503194d3e4668816a69b040439d534b840e08a245ac7850a6a15ba1afc35f06aa1cea3f5c7eb11694d2603f80a6a68f022c0c353459f520ff47cc534380fa039406353418e6e1ca41b7533f89021642871d073264214ec09890e2a67b09bc114533b863a0ddc19b516d807245b299cc45b0c0a0384615533787ce030c1f453358a021cea7facc5d11d1095612a82531fe94cce06a80d31f3d4cc60ae838e80f701ec05a532f81c2035c7154eb7805a00c40178eb6910322dc4404c3981ce0ba461c8db2a65b0d6409e532b8fae22dc33c532989e213a45e053279f4641143029040a64b4c8c5a2875117994c8e3a1874516554c86839853ea4bf1d2c92f531f8e5a4c7639c853e85bf0a1416f50df88c2437a98dc2e901ce0c6256cc6c50d9a2b6298cc039006612ba945c35705ca4a2a427c3d9050a07644278396a62f10cc29753158a2606ac402888ea61b0a3c98692e6a6271ea419390d8a623057c08d530f851e0eca986c72507694c2e04c81aaa5e70c9c9795309865e0ed2983c549022213a428953058de6090c33453038de61b0a980c07f030d4bfe0e18e30a5fb20ec19c52fb8ea24be61bb831d25ef044419c52e187a24b8294bc31d252d4a8e3a492a2a45b1d2491652b98d8e4ae297ac31f07294bce1ee8295076d4bc623884a2a5df044428b52eda3261ff2975c1030a0200840c352e1823e1d9c97052e98ea61e4a973c6e107721ed2972c24506e5027e06e84e510f6027a971c0fb027136666cc8249003e061a970c377063a0d4296fc1891e954b7604884aea5b7083419f52d98dc21ed296bc3270e754b56301849ea5a71bcc3b784410cc14b4610b874f0c654b3e3b58792a59b1d4c3cb52cb8eba239a964c32904914b1e34e87aca58b0a2c16652c385160bf2960c28b0d854afe10b8336a57b05a495dc4eb0af14ae62108634a56f11cc37584c6a56b0e9439d51c388e2470a959d1790d854ac63b7873aa55f11dc936c6f324d949663aa9258a55b1a842bb52ab8e9648b2954c88711254a9e03e8028a54b1d2c3d652a38d961eb2950c54d0a1d4a7e3659138a53b055c09b529b84660b728e4d1c9069d4a6622e84dea52f186c3b288e6a1ef1bac87b5295902a2402949c06f00d615c2925c6a324954a461908394a51f056c09e528d90821c6a945c26b04994a263358644a37f060c0c083ab237d4a1e0b38394a50b0e840c442c7858e1b0a295c4e90a554a0e18f8398a5031bdc361527f89d2143a93ec3a107d149ee14783aea4f30ed414a83ec89bf266426f5277810e033293ac0812219474e23d91d2a4e716942bd52718b7a184a92cc76924b149be4858803034d49b622084cca4d7)))) (q (q (ReplayFast.packedGroup 6 0x5843c8846b0add4866203846108514856233856aa417037424b809ca24305140d7920f024543ce34386d10dfd42f69b2813886cf0d8c1b3873a9a97118c221435b80fa0394053435386b60d4c39d4d33a6860f841184d2d92ba256c0384d1d84f20e3a229c04108a5003e007801700e1108e10383308013003400a8070800f0024003849d0846027267cc06500d215c252cc1bb14b133be379866299c3020404186c2995b038406b8e2c994b099c9e94b79805a2de2649c1df2491245636b8914991b056c9714c7d81ca443251ac3cb11d128ae5158a34970f1b448c54a35a416486490d4a2b9712482a265ca35099628ac2dc85b5145928ae2658a3b0b762e1a265c5a70b3e168c51544c98992132c36142e385c60bb436145258a4a048a157c027087a0922153c2a70d3a0aba63ac06d022d31be0348067085a009c1144c6181f644b262cc06921e5315613c82710c89021e04382e301911fbe0fd87ef0225313e1738249003e0322624c7570451055e370872102ae1ed2621c2c9059e03a40534c41810a457a5e1c6bd17852f96022804726812f0e1678b35059904860a180ed02412de63ed87f102252cf6072807d01892cde03b809a966b1884313933c965301ac08d4b13989e064463e4b03982206746274a0f802a0154053423180fa03220abc23102ae1b8450786b30f221bf20abc61502ad296e46a88530731294e0338065071d288e036806f071d28560a2814b18de43d462f4395872a284e0d2880310a926660a48523089b048c65385548463055c2f387290c42188c31386250e421b841188c97244e10bc6778031142624e465c8cdb057e09dc187844d181e092467a8d1d0f2e0364665845509ca4c4401f825310fa31240a587d8889b33bc01886210c46189c15f8277061e303c34a8249141e33d468e80d9089a332c67c84e5007e094c0a9899894271b8462a49cb81ea04623c0c1930f0108c64e5823102ae0ee439486210c4e189439086e10efe1ecc91387950b7e10bc509811b023201ac07a822907fe18846468ca318ea18bc5bc8a5b02d62f92509c6210c4a10bc3bf8cdb07fe0aec6468ca327e218bc59e49cb84621f861ff8cb68f03036403b81af013619c63f081fa846308c40ab86210c461b8448b86710d2a09dc66d46718e421ca43cb893926223adc31286230aba111c2b385e70d661a4c3818915057e19c461f8c0518b6310462c8c6102a2036412e84b9217919c633883ff191919c60a6825d066a502433883ff180d19c60ce8ca9194a328c6599121092e037402084b909bd08c6394924708d211ac036893902360ffc6568c3f27e21e0448e8b2882af188431181570eea08c433889cb192e32dc509869508d61e046564a13846219c44e58cb704ee324a4e6c37b1625272e33882311426055c64b86210c46272c33683811669272e1c08b368ce308c437081570eea19cc3388cb68ce7188431182790d2a01b41c746718eea1acc3be9405227632b2118ca1302ae1dd435e86210c46189c370829f242a288c52981f503ee272c63182cb04ea4cc41c7806d122e3adc50a866d0ce219cc59a89cd17861f541878111103209245818c41188608c410d4c638c42189c9fa4a158c462fc24e5c1571426288c52981f703ea48543118a1519b64c4415d89cb166e0e04607819d1891272e31086230c4e0a7c33686710ce62cd44e689cb0faa0c541878381103209245818cb9043608c46654a538c42188c529866d14a1288e90a8d2d1426055c3708c2119c2288c3ba827526620e3c631806d02c206746a589171a66142c51e4ce18d7a188431382cb27ea338290acd2d0dc20afc35986fe9a7f43a441b4d2d9426055c3ba86b30d76188431186e128021a540368469071e1c0c15f84af173a0ffc68eccf519de125c6074cf3803a029a52cc1450245288e1ff8d049443007408b4a158efa1dfc67c4a138f82055a507c6b30c42188c37e8703062a282e2358694924b02ec268485b924a216a501c39914031a942be49398c42189c1398228926b182467a4923a2b2144a490c6c70842485248dc91b19452476651850b195912362e784f10af1055e0ab93e907721b84246491b8c1234b248bc6210c4a10b242dcca90c0632b2246c85b0919245618b870290b707e465485f11965123662a866b0d221a4c49a93f306060afc18b830f12421234490891514020f2442d49158796216e1f38d1c891b189c31182490e521c8448a8917091a24e449d885b2815245e39487211236247442d9408922b1ca43908915122e500c42dcd9d1e464fe43cb448d863e19ac14283cb0dd20e4c24690e910b6248c9a083750f22100c492c6070c1234fa491c7290d761c840228f2322da01c425789249243189c31182490e521c844918a031416288c49080711e462814a068a12940b1d941e7884d046633ca49ac6930d2219ac35986211442283c18f87030c4224dc3118a59126a1ca43138721062e0c3c0388249140a3c8c14283cb0726214c466884d142a50361c29340a81724e449d8070a813246c48e8070a807245448b807082af055c5305401862a09e466d4157a802164c9f483b903f22dfc0ab8b45157a0c7c1e68167072a215440191731799055e37093e903f21acc5a2940316c6055ca029331187e501e0888bcca80b0c5413c86fe82af336c15d831527e2) (ReplayFast.packedGroup 6 0x26436782aaaa2701ac0328318815303a40545511a29653d27a2cedf1bba06747df4f0f9f4a3d140e38f0eaa1f1b3c46a550d84ea0c62a85ce2f1e2607447e0541d81f65072a84c1a31f7d541e2048488aa0b38e478e81d11fcd540ea808f3b037e384aa80c1bb036e396aa37ce111f6a3c440e88e2c9c2351bc79a81bf1c2153fe7a38fb5038e3c42a7ec4eb0bbe2d86239857e9687177c45d4b15962a2d0c1bb8b60962b0dec58a54fba76e45a41da54f98d820ed2774c50d1dd153de30d876504665182a72c74d08425394a7ac4eb29d553ce3b5853ea9e305a40f78e88a9df3da47d981931b9953b6197832702320e2476551d589c221b48ea54eb88e215f2a74cce1014d539e99d8a189887310c03f82cea9cb4e0c31a54e388ee4652a70c0e90159537e35494dd8d6e12aaa6dc409085d0e3613a838ca9b3119c21654d7841a4e127aec6df235934e67ae94d7033e34e22c3c1110b0d50961ee9424a4f34f2ca5f8428a2cb00848b246dba4f20ec2323c7550cfa4964322864708c2101c36d84289a73535c0cc8f449837306c69c819f0342359aa6bce8b032a3a7a7aecfa31d8e06447ae54cba9962d141bb8b62a9ab2d941e78b0c887f012421f8028a9a709ac12452518ade4f6492854d182b604e29b0c24526c14b963b892e4a99f33f467d8814a99b16dc2d08b98a9970e041bd8b16a99313ac2be54c7859a0d6c96154c5808a010c0f44411882214028dec2f9237a0c02a61c32d28fa0eda89fc3cf150504b636c8757279600e4310873b269a458c20586c30a0204b41b58ca50cb644fa096c7570db23154112838f227e04b432d8372a98315bc0ad816106d152fe9e5806f08d2089432254bd8f4213ac4724b1587022c52a5dd3b722d20eda9e5c64927960892a5cc32707be0edaa5bc30f22a952d636a86ef08ee389c2668c7d27ae12ba8cac6f7232952ce14a83e1076d52c623b86d51c4e31f425854af80fe02aaa56c6d70e0521261a782dd10662122a55c7bd17995216122948506e60dac01294a982b204e2a53cb6b07922d42a52c0bb09a54ef60bf93bca37f11ec36a91bea9470a4c11f820aa9430c0c382549f8b16163427f848700515276121820aa93713f42428588a2b711ec8ad54998daa11ec8e987350d85525e37784d0a92b51f49ad5493850a1ba452dc7a314b5524610b93731a7e4e3aa47c30504fa3f42a46c3770792411aa45c6f105160c3c36b82f922660b22479c4f711e55226147938c90eb21d4425548785161b5c3615485a1560dc4a41c4650885461e36b8481230d520627b91d2a8ff0c9c1da547d803e008c0c349058f721abc482547b813236c29ccc0ab01024e628dbc6e1051e46daa3cc31f250d4dce18f93729b333664126536d8d224db28dfc7a9237d1fbe0a587eea673054c99c48998bbe226283dc7a920f5103e024840ea7171b6c9c5527f8e9249fa890c0f122414dc68b89370824f017c093511b84f2446a918c74d246150ae2e0942a8cb709b432d45258292149250ac15314291e060a28780989f039c62748b588d622d2341c7690d05080630f82008fbb187c3ee461d88ce15ba202c61d0809518e0ad9462a80309cca00545988ca5162a10c47d284134ce0728d3297871aac5e1465988ca1962487c6e7121d51de368938aa61b0ee498653058ee24c12a3ac5b924594cce06b9332a65f038c997532d82b24cb2471c26911c531f603e8c7ca6df099c9b7408781ce021a9ebc46127ad08c60728230a8e7119c48b525788c2495a0c5c6ad031544d62309134a24f00dc89354718dee030c180546f836e06ec728546d833a3b2a9c7c745271d4b1618792c4a8d7215c1cc54698ee219a2a33c46b0ae1476613a91d8a8cb09bc11254638a7204eaa30c8e5108a0d3aa09c429282610b2a00c4692801517e37b9248a8bb01bc03486f10631516e3aa8644a1a3039c064808721a1516632e8444a8af1bbc38094558d5e1342a29c55d0a79514636b8700a89f03a452a544d81ce4922860d0c109b9512e00d842ca893006c2144a4d881210a251dca41149228ec2d58a4ca88f1dac2a25445811a022c361523382be48caa21c6ef08ee1b543615441863e28d469f8338a87f30d40c08028a87b1b2c23885a3093d50ee36a84771c4e50e6171943781ce36ca93fc5b524fd50d6237849ea8671d4c9135431a54a0c7494a542f8e461cac3cb542d8a7a1dac476853a85ff0bfc5558a9b0bb62ac217fc2ff1752177c5e942ff8bc217745d542f785fe1ae417b542b88f61b7c2c487230f754f8636c93e0a83f507c2555429a2be42dc203873b065a00a2a13c4e10c6950961939236a8471c941b64a5580fe4432520ca550b2a166c2cc8a40977729245dd85b917c14ee639c93b8a8430284148808ea14339cc85284bb2141507e371910d09592f1639587230f2529565e28a550b3e28f25e2c5a70b422f12a0ec15906b204daa0dc7db1142155aa0cc429243210242665417888633bc223534d82064d32a0ac07501a20272a09c6db0c89504622c87daa81f07f411a540d806211543ed46718ce20272a05c46300e150263c4878f01f150163ed881103f5500e0b08d1ca6e3008c123824906564dc232dc65b0de20922a00c63d0d294fe636890daa7e705841c653e988d210b29efc465088d4f4e11293df04514cf625380a6a437)) (q (ReplayFast.packedGroup 6 0x4b44e6877507121d0c59d8b5b14ae044497c883d105643541dc8ae123e61a34390872317de163ca4783a7160a1bc436150d5aa524352b13c12d0e862cec5ad8be30f4213ac52b92f9106e4de430c861b17de4e2c5f8562382fe52ca857c74309d605acb13412dac8e588c09689d3139e2f5c59d83812c761b7c52b81112c962f8cadd817f0b8242bab25c75f0a9a13a43a185a10a262214446919311f256d43c18bad2c9319ac8c55647ac76555cb16c47b2c5957663d190c92bb158fe3b887ecac471dd4096856917ae2ad459d854d0702295c0f781112c45296652c951aa22f18843ab92d6825b04b423d963b18a7170489848618f4e1bc488b412daaae0c9cb1d87730e861dd44e78be316760e0452b81110b4221841e3961907ee0fe4096854322a6465c1358a5327fa0c6474f412d878e58645708b3b14ae2f8c4e983270f4a2ad4b1f95a525e60a543ff947d107604b419f821717dd21865f18a570b422cec08889cf13a60c9c36f8c53160a591c2d081ef02d256943fe880323262184a7e8403175a0c0c8e84c538f4a1dcc1ee92f3284a1bc44e58c531dd658f4a2287af26264d348b18187047e150ab23cab507be454cb0c8a5327fa2b84a8683051d7d555e5bb8be31676555c52b5645956a590e5f185df175959060f481e5010a03228cbc0470f521b5437892f3052a08fc0bb95f7232d58fe1e98b04ac7b1bc48cc563b8f7a2fd2a43c6f1290d58e6232853cac6f14fc29e84f9088958d611881e2ac670f2c582563184d20c62ab1c61b08e6558aa1dd43b23a158be2a68ed0ac5b17048f9962b8e461622b14c7570c91589e2d0953aac4b0e04a2056239f624ff475555dfabbe0edab10c3a70d855766aec88e48e0319ec380551b8daa546ab0fce631e7a06dc7e6561d88ee12bab0dc47302da0f342ef90acaaf305b4a7a5289841a1d5c944503f8bfe40faaabc5a102d613ac3a1831f2aae55e2b0cc3b92911585e0888a74a45748ac091553b8f461d841e483212a7655daaa4d4452a91585618e928d25f1584e1dc927aac2320bc45753798ec24de2b04c5952c114b063708157258147ee8fd8512ac1f119c21850f1a1e250d2b06c7570db21922b05c039006e19224e6c381139958262e891b8a46313ac918524194464902a95c4e92a55581e1e58a6eac0b46f411f916aac07080c165560188f612c2affc61b0dce11cc46a55fd826613ec08255fb8cf60dc2965c61b259557e637883ecabef1ca419383df297205ec697817722bd57ce23b86ef0daa133471393d72be612baafac77320f5296663e84ce8feb1fd452c55f38142028c06255f187022c2aaf7c27d060a0aaaaf6cce1015554c6480919329ea13ac4838889121221b4a989560abd7486486d55e98b6a167c5cc55e78d761ceaad7c3210e9256baaf2c3df277d578e22f941aabc305fc9dd55df851e0f12aeec16b0af9576e3a4879f09d254baaecc6a30e2e0e4aad7c4e92b5d575e0b68167149d575608e822f06e5574e29088e687670f141d95027a062409aae8c59f2575573e2b3855d027553262cf94c8ab9b1d549e555cb94ce07bc4ff55c98b3e16e452755c78e46163aae1d5c31f9957160cb8dacab870e847df55c1884250d2adfc11112fd56f637b84d0ab7705fca5c55b9852a0f841d955b7841a4cea330c7690cc156d62ed91b8ab6711bc46a516f8d961bac8b755b18dd62352ad7c7671b7156b60b5951eab5743a48c9859f220519a602380490cd156a636082caab4f177c8dc551f89d6547aac1c16525e540c6ac1903090f721ec26e55a583de05a40d255a3a9ea06d445d55a184060dbaacfc203049119c603b80d9032619c2acec3ef07f63f32458c02d0062145a43cc5e5116221e2acdc1a9067a20ec3ff552f8c3654baaccc3f10349565e0b58beb02ca4eeaa9ad4cb071254d4769816502360464a778cf380ca33caacac0f90231528e19494a2ab2712042c6559182da53d442b92f499ef00940138cf6ab1f223441f558da69a0612ac5c481232956268fd8634ab0f05acac0558587c64b92ac1c3f11f4556061e58285072d55fe466890eaafb02e4075557b8eba194aabcc3812aa555de1e49290aaeb10845fd51a983ce079405c91a8aae74dfcab0557181323772ab4c3cb050a55a2ab7c50f111a2192ab6c6cf0e86085c210938f19a618d2ab5c61b0dce2352ab4c16b2a9e559e42b8396aacb13dc39d55638dce235aab0c59d25e1058e2af8162aabf464ca7a555d865600a2aadc281055225849c752a189d24a82a96c7432a59556620f8419217d555e5018836aaab1bdc24086c2aaa70c7c97b555180fe0632aa7c16b29e93ee63b8824506dd3b667dc819d1db1280e8c990e91405553640281a4aa971bdc2665549a69a0632aa3d4f525da06a2aa2d02b29c23772aa1d46b29e95506401882caa7f464c2be553d83223da2a9dd5272a732144a9bc57d0d42239aa9acf6913963b4aa99c16b156154c60cb8516aa5f1d8c473552d8c361d74a5e4903a776474c0be8179120554ae2a68512aa53272c76555278f4622a445788e723961a8c1cd552588ce10a2a7ac59d29e9226621b8899121d548e0a7941aaa4313ac2d0951f88e615f2a88c59d08e25442a8ec021004a0612720c1bf1c81546e23b84b0aa33186438351158daa4452a8bc59d29c954560df8fa88557) (q (ReplayFast.packedGroup 6 0x5a9c0449506a49713ac3d1816b2a9e492caa1489189d60de43a1876106421e8c5678a37050253340b58890a55b1e8c51b8339163949962da95aea1730074064487790ee2152857c7430c32187c21086c724c91a6e275859f255a1eb434c869b11ce22a485c4ad58daa434c2e1870307761a3415f84ac91f70444a2043798f7a0de2256c4b1095a2b5423c93e9234d0de6b3596cd2d8e42bc1bc87430ec20e4486985c3077658b4527943b108223ecb6556cdacd61e8c8578761067213ac1bc874306420e4453190d30b860f241dd95d911e25b2e30685470f0619ac8d38705057e2b52b64d1a70e0a1bc4a8950af8f7a42bc5a3962d166542be8578a108d4722a445788e723961a8c1cc566b8f8204b2448c89110a259ac42a56c794c642bc9388becad8b28442db8b1cad87298c2d08becad83173c0b592baad7f13ac2748bd2ac171b64b05528788424a1ab5ec7d307255aeea5780ab090e0e2aa1ac0c321d943c623790f0a50f1364a1a43d786420f5c9434a0187ae2802b5cc28507255a7e3b7969ead6f101c21556b58cd64fbe36b86f127dd5ace37886fead631734ac94a318d961b1451852b38dde4aca226c149089956ce36595b2ad5f5a1442856898f4a5a22b56c3e703cd5376a6e91a68ccb1bb433254c78516531a482c5bf12095a9e37b96a6ad570a2c378830f05f15aa637882faa52305ac94856a781860beab52c6d311815a8e0b594eb8b4a53aa932c8170efa4992a9bc16b2a6d5a861429542ad3f11042a2569d8dde469aad6c5a12b59488e2c5858d0e46488aa1dc743064250eab4dc55b0c295a6635786b70dfd5a5ea8e8444ad2b486c30a5693919a2132ab7c5470c29187e30c84212add0c8e30f832310295a461478318ad1f05a4a7a568d86f204447654a5988ee2962b45c28523815a2637b92c0a563188c9585683a1d223a2333c76f0ccd2ab60b58aacac5758ac3d955398c321b1c46a543b86f24bda1cdc321073544be377943a8e031bb4380867b0ede44bc3f65527802e5a0a500c3210f4205b4a939539140147061c991c10f595a1e3768700ad0b20ec19b552b8e8654aab41c057022d44a613a9128a97b229c275857d0d4252f2b40c1111df559fe21d84128ccb1b4433d8664a5fb4bf44834667a1b6486433352b189ee4ac2b3ec66d0d92598ab23c23310a2211c1a743398b420ce2af5d64715c11996af58664acef008c0c2567389ee59cc86552ad920e24044739193255944ae27b85912cee44aab3dc35b059559e686487cd258e0e4ab3bc47b0b9959d62dc95ae8e031b44380564f850a593a500ca01073548f64e58119065e0ec2296c11f0bba05a4296923d0af1543e3d182812a1d314e23d8c52aa1f11bca8756738ede11049d08c610a890936136824cace305fc8b4939aaa4f0f5c190816d2a4d0a9615082a511a959be4468512acdb1b243ef566b91ce1f44350857cacd351140c656678b261a32b32cc911fa1598e10b92d119a60cf2b30d0730a8129663778a592cbf4f5c2554d3f863e0a0410b83991a7e0cf2b2ec4e110564464155866b29413ace10b8eb2acb713dc9895659a88a0612b2bc51322b215da17ec0c30dee465436082fcacab1b4c3dc5653a1d222f2b28c1bf1ca5593e375846f11ad59363358654a9db53b491650b582da167c85a885523961f444868c5cab6311ccad84c5d8f5a1a6ca64433989d604443a1831f02d60ce42be86a50d4231741cc564b818607a2b13c6d70595588e39c9117090a1642b0bc23f237955b636b82ccaabb19b496854bfa84a4f341244339863e1d0c45488af0fa2222441d91cb0a260ce41cc877b0d462192898c47b2261524e8c992ba989f09a462750a9a97e582c03845878c36524a096d0a9025a55742c3963b0dc20ee498691b702fe4be41f64587825a557414790a92b7658ec1dc930d16762ad452b89cb0b0d55765bb812d0e8658ec59d8381262a2c14a20811114ad4c5637092f98de24fb288bc3292ab9439652b81ef156904b65709117139a43941dd812d0e86295c59d8b9d16b60c7497c8111013216dc3b0883d106e20fc4158843100657bc0d481ab160a05941fc81ef06a22ad408e83e103c9445e570911721ca0eec19390a9025a1d0c52b93152c462e742db8b3b17ae2c1408884e90a9a57bc289888d10594c5652b91170e86589c5eb80990b6e13a42a68b3b156a04440f79314a22f2b8485490e5078a0eec3b984f7222e04b4b2354f9a9c21c0aa76d1c111c14a6e2a284632021464613e8305253543963ba964b21ca15a41c489cd209e15345eb50e5a322592c4e68775071242a4ab6812d02fe53e47b090e529da295c0cb80ab1b894646b2589cd0eea0e24ab68fa7232253b452b81ef2c2d4646b2589cd0eea0e24854956d1f4e04b48c886db0156272c6e28ecb033a295aa7cc17f29f24542b25cae1025a55b48548327232202acb2587750ad22e7452b8bd7013215346ed564b825a42a4ab6963b09ee1dcc88b9647973a2fbc52b90ff167555b60968b9d16ee58ec57090fd17de55b459d5557a1d24dca854d557025a589c4e78be32c761674369964b15c20ee498691b721fa05941d48bef2c8e42a2b25cb3b0b8a295c34690ff17dd591e10686c729c9589e0968b9cab230f8ca455529879a564286ad37b0df904b6b13963b2c8e170423d86df0f4a) (ReplayFast.packedGroup 6 0x140c07b877506821a3428283b9144e2dec088866d16fa1bb48d3870116cd141607b868d0cd61dd41a0850515c627fc336811115ca1bb48d38701159d141607b868d0cd614543e0812d063a1d0c1a0877507120dec3b0850514ba2f6408885e3173e1c062db95348bc72974a4096c917ce046c3dc45058cd60c7407b85030e860d043ba838906f619943b0866d042e1b2499d883d1082138441592b90c6a523c2828ba116121bc48d345058da61ecc38e868d0cd61d0c37687ed234e449c2f185051ff51456274854d063a03dc281874306f619943b085150f0623c4443883925ee4cec513820d07721b4c4ff8c1d14ba1d5c34686490b26479a28ac31d01ee140c3a183410eea0e241bd86650cd61454380811111224bda380c4e90a9a146c3e0812d063a1d0c1bd8761144e0ee4369918b13fe28e438085c30b7e28dc52787a12b6a415c50088a88e031a3467d8cfd0e0e297228ac66b09d20c7407b85030e860d043ba838906f619943b085930d1a14545138a5d07721b4c30c866d13fe1ecc52f82170e3a1fb49c29127197514562c9866b09d215343a1811125ee16dc41f8841111a145420a85e30dbe53722f1c68d0cd62d9c5cf83b90da61864336862f0f661c6c5d08cbb0e3a32943f640f78a061d0c1bd83c501ee153427485e3063a1ef4531811125ee20fc446952b0a2a164cb6185b7082a2e9436b847b095503de07b85e38f7a2d1a07bc0f70bc6587207bc31d0a060efc1e2828f0eea1d0c1a0838906f61d843d084eb0f7a298c97b87b9106e04644e580f726f2008c1db86190c362fec5ff870117bd1ee627587a102224bdc623928c8bc70c743ba874306820e241bd87bd14c6044497b88371086178c36d8c4b188e4de22f1ca6306f61d8427785e70db63b5475081ef07f2178c1a887f511651b6e98886148ce352045ba45038a061d0c1a0877507120dec33287bd17022d1c18e8a6302224bdc6738ce31d9620dc08c89cb01ee4de41da86db09d613a43608bed22a22f7a281c6650a062c6c338848b06821dd41c4837b1422372418d87c1025a1ee456296c715a93726281867106821dd41c4837b0ec237223dcc28f0dc2122cb6290fd261a1ee459f8165188616fc363820d29ca2cca6e4c48b2d8a28448288ce71b9204b42df90fd16662cfc27590ae9b9307e47d34503acd60c74338848b0e860d043ba838906f643f4824811119ce338c97b8ecb106e4c4408d811913964de48278fa700da019400e8f610a06064c21880a71b91412618e86650ec2241452790fd0e86289c52e88178c3213ac3d0881710ca13843e894f502ca4c3495c821713fd19c633887c1025a434c51b467186821dd41c496cb0ce22c74869966a8ce31d0c1bd831d022241446738ecb19c64bdc988811b0232272c41b904f1f4e01940a0801d1ec24de42a981ef0ce2140c6e2933d20915b2e2c99654ad8f02aca57829b07695a9e00e969380ca045ab42c6d529661cdc8e695f6acf74aac10b9685120d4a0614a928086fb1d841be878302a6053c0d5553b89e2176c8d152ad90a6215443687d1100616c40b58471255a15ec2f981a6a91b05ac9f1c59b0ba24f8a978c5a525e14be63e08a56a5131bc4145830f2cf52b5604c8dc48ccb492c33287c1178d199692583c907225a4c5e78b2b0cca0eec56b90fd251119969258a432d262f3c3698b2b0eea4c941a083890f4a0dec1e4832107221d840ab92f90b2616fc5e0929102d62144a9d883b108e4ca419b8c6d177208341178ad507ce2beca468f630cca1ebc5e586ed0ede552297cd24b14865a4c5e786d316561dd4992834107120dec1e4839125f20f9c57d905b2882067c7d44ad58da61bc4145830f15aa59eeb3d82faad27492c3ba94aaad1b176c94f56478daa1c0ab1ec47111a958763e0963aaabb1b24aae55638f42558aafbc7a92c7954260ce9508a9870a64a6155558f4e555288ac7a72229049e02b8126a5631e9c95852b98e9a4ae2aecc6d52c394b063d292c0aaef1af4afb51198e9a4462a4ec32929394b4636492d0a36f0ee48db53f5840e4fd2a83d11100e250ee02184d2a8631d2ca185429809250a2956c4710b2e128266ac6c925a2085c66a5289a9222f22925c7bd0111415e523905714b9417eb2080e703d1415e27490ae9a931b1c9434a01907622fc19b92890f052246ac7952a908b35247f38eaf034636ba332c76119d20de4429877f2d250de6190964719d10226b35866501120de43ba8391068221144488b47077e0e24a46968d07ce272c87a901521ba0fa2448c5b70eea0d042df868d293610bc1a78421167e0444a9a48458cca02241bc8ba50b7e2c74a1d883721d255dc0b292228ccb02241bc877507220d0451b8a630da60dec1e487c1025a16fc346949b0f722974217842107120eec82b83e7061e408c2008faa869f1dd41a0837b0712417a044c7bd01122fb4527834f15be3304428883b28762cca1a7ca4f0da62ccca1d883721d233a497c8b0081131d0c3b083210f4613ac04488910b3a492c8578a6314ba27fc3ab83790e861d8419087a306f60f2466095d910a22114965834f14be08bc332408989d60de43a1876106421e8c36b92ad0b3a492c8578a0113fa298c52e8a110f4a055c1e487572bb22114636822f0cca297c30d8233270a281c10686f105160c3ca4382fb0c92))))) (q (q (q (ReplayFast.packedGroup 6 0x172a406c6f12229202e23d85908feb1bec36147ef9156192c95b47b98876151238dc6d52bed191636a86d715991566343870485430a842514525917622ac436847108421b1c96a92308a0b22ec9c192b88a07174c95e44a1810a488222bc463088d114e042818488a31b448f84443877e3dba215c4812869101e2d3953a86bb582408884eb1245086e149955483fb04d40fdc0c307c607a2090c66b223103b600f8023031902de39d934d0b06063203ac40107f20ffc819905d20de140c0fe81ad08a202dc03480cf01d2039c6f490911cca079c03a81151dda052c0fd880b101a47fc47f80b5282a482c25b8d3709164224203842b226902dea6281ad0a0609d484880e1016e425422d84571dda04840ac80ec824300b40a981fb101e480c1c3838f06821dd409085591e7e142c1ae9089203645b401f923b212d02de13a8d251a46058405b8eed2662502408b40b782c2424407094c5035a140c13a802d029607ec405880f102247fc25080b70c8a422422a821b08d6118c84b908d08a6097c12c900320360aec652421b801201c4064803705ce400c80d8253007e1f6a05bd4c5035a39940f480b71a6e118c29b80710026110a05bc0b7016a0b4403a821b063112864088863101647fc0b09091035a09d425b84a11cca134c05a846300ea01c40198de8894312dc322908908aa138a22bc11521ea0792228c3f908a107f61fc81fd08a3182484841fd87f2149425081fc84370afc6f441fd87f2100481983ff20ba09d41c7838720de140c0fe83c507761b4c6918d2504ea1db43a9821b1cca0c9c697939d0f66114418c8c0900ba115c7bb83b703621ae4afa89f72d2a1bf222bc76d04ea4d342c18d99030e0dcc66794450a0a1be43c944519a4a348c979934d0b06061c04695f68437039c18c829525e61b4c9a68085244a55540c341fd87fe0fe482e8401206609d41c3838f0eda41bc28193fd1dda052c6928d23053e0afc1608de903fa0ee43a987b304363994187835581ce50dc37780ca843734946918075013623fc40681fb036e06c479f8f7706aa06242c1873a83fb0fe4200903320de0aec80182bf1bd20ac414f83ff20ba09d41c3838f0eda140c9fe8eed029600b46928d23077e0c3c19383b7289a399401d807501361f8c47f881b101a07ec0db8f3f06ba03ec09c901b0a0a07f4129909504361f54228862908ae42349eb9088885751dc2154137827a04dc3b593648e0358745f946718da6199e3a987b28243052c0fd91f90241191623380390086039c8ec45058f1e14cc39d45038a064ff47764503832206747bb8de902830afca2740ed9e7e05040d681e90a06030c173901b0a0a1494076819d18fa37a2292c0e1212103b607681fb0fde202c2858c712112048c292851b24ae4232282c0ed007a00b415f82bb1bd2400c06c819d04a607ec3f7880b101e31c43ec854b0245140e0f481ad1e7e03b40a080651a4a348cb2083190dae0afc15884c91bd2423406c819d241e1492250c3f907fe41740b090950c0e12840f784c18c2a295a250c3f902ba3bb455289fd06fb044453c434f88e21b3c04c84a108aa4bc2192c0f71655084e25f8e3e841f36840d18ea081ef1914335850501ee140c3328b1b14220ee4562874306821dd41c4837b0ec21f0409686d3041e2c74367809904261ebc2df8b3309d60a0c59f867b16820c94ab084150c924f2c1068ca5003e008c05581191b6a358c119850b15de1e0c37888f70e0620ac18182a6864b186c3d0886b10d2232c4739193109a0c6ca758aef02ca05a4a598a788507446421095728427141407b820f2d8a2c74322868d167e4dec210834e841f03dc28286d30f8204b4322866b0a06199458d8a1107722b144c0897d0e860d043ba838906f61d842e1868d167e4df42568a590c321b240488c7d164658b459987a109d616842398ffb20ca393c109820f01ae130425f84bb2372418445588a9115e4f5c46a88bf11ce20141a7828306fa0c94aac46458a0a03dc2818665163628441dc83410eea0e241bd86d30c8a164cb6285a12cce1ecc2568b330e461c14a2790d68c8b1f040968a11158a191483385c3163a02646e894e10e09191636987c1025a284456287430efa199c3ab864521b61a34913820d082a16fc58e851516662224275850e8ccf2cfc33688c71681145604c86cf218d141618e80f70a061d0c1a0877507120dec33287610f8204b428a85050cce1a343388a2714ba0ee466a89fe8ce34bdc41b87010ce213ac2d094ce8ce31ee466a871b077219c45b647b997ce52045ec471b95ba520456f4701822254d42db8b67173e0ee466a8ace8ccf0c742c987af0f62170c2df866702224bdc41e8837107e20ac401870116ea2e641dc8adf013257bc0d58b0103de0fe43788ab129f20f846e347018f4213ac3dc8815023604644e58c79192a019400e8193014e3032333c31d144e28dc52787a109d6205c52e86671a06535c8ab46678c42289c33d868914be186c5029385140e0834afb8a4d0c911416332850301ee14543e0812d063a1d0c1bd8761068219ac3be85050b261ebc3d885c30b7e1c0438d8a47146e293c3d084eb102e29748ab8667041a297c30d93848e37044497b883f111a144c28c84eb082a2e64914842117cd1c065138b7502224bdc27585e3acde20fa282c66b0cca) (ReplayFast.packedGroup 6 0x523cab188249d6b0f7c1938d0903d642a49cd8eb52c32046c5a38bed17ea171c5208a63022207e47564eb59d6a1c4e0f587129d6b45cc2a183df194a466c1358011064e07acabb87731a5e4e6c3d48eb5232e0594aea94bf0b26171c2e287532ae657d45f38bef14ba510c0fc8111175e069497696089d6b45cc314821707be466c2a1826b1d6a52fcaeac6b10da656d61e29146a97f3024a5f86670789465e1db94550d62302275ac59322e61d442a183df194a466c00883271a1207acabb83750ee634bc9cd87a90236171c2e28753232e57d4a5c944302ca56d4088833f1d6a20fc1fc8803034945ce2a183df194a004419381eb215255dc3b98d2f27361ea45a38b3316762b143a98595142257d498981f9297213e427d86d32ae605940bd80290f662cfc11f85c522e6510c59151738f4211ccb0488ab115e348c402917315dd56d652789ff14ae28e45038a5d0f4211ccaf39608aae71a1c8ab5455a9664b1412443b1abbe0ec2a29c02704861112354c6a928a942a61ef919b0f5604d43b987bf2b6a0c9c1ef939b233600440f58be316761dcc69795f5297204545e385c71482295c0888eeb07f23ab20f5c55d0c290046ab9942500221eacaf940118a860f7c8cd826b2baa25041ef919b026a42a4ab9832725ca07ac0b2801300c6150c13587731a5e4e6c0089453088a538c4bf89e9136653344cf96190222551c04c8964abe732f41e2401193d225fcb0c87530022275c4b28035006e085c4d989cf03f2044474e50a987be0c9c9cd89c68023017c02e80110db242a21aec5ad06b9579e69188aaaae70f7c8cd854304d655ccaeac05f071d571e4f287bd13d156d6391878f0a7d56c636b8052ab4b1b7433e945aaae70f7c09a80110a86466c135824900ba3e04b2041eb8022150c1ef919b04d60c9c09a94b3076e092436081eaaacb1d2440841eb80ba00340f5926d01914bde23494188e272b8438987c115d11c4e38987bf15d51c4e2a183df194a2b144b29577064e4e6c56f919b06ea08bc3b98d2f0ea64c4cafa89ff09ce52e40fc859b15ae05940bd8751022241cc0d2949d294620043ff8ae515862334444883b0dd2144c97b85470e2659343c952fda5fa1eb286cd11721b15566348869300e155562df8670a93f1bbc024804308ee133a8c0d19523013f6e23184cc8ca33fac3288fdaa7db526c875949e8cc319fc33050bf8dae4fb2277c04500921512276c11123fe242c40181a9012602540d289071112242427087490d96108440892b924be146412f845f042213b42778153217d54d6a7d91690f5e499aa91c1111bf54a7605380ad0dae3382079c0f32539502e024940aa19308cc32b88c9219233a2a72cbeb0ba62af23ddc6e10f7535262d48d489db313dc2408ed92ce51f4e51a87d3291d53762d081112b4949ce2389272a9af0c743a8837728c1533e142961a85bb1ba416e54978ea24bda331d49d0c76198a778c1111de1478e1b581dd06dd131e239953b23c6131aa3cc19d1ba550de0d88e64a86b24048c994ea96c313c45b04c6990de31a2941c31f0e96470232bc7630cad499e3d395e70b210de63b283788e2f13ac933471582d64a0a2bdc5df0af51c3e06e95228e131c54384870f0e2e36e2a04c6230c421a529bcc90909c24b4299ed1f308f61704ae35331879a51e2984c6cd0502215448585a702d61eb43868398a60b1b1c3a385a30f5931a630c87a3050259b23efc6190d8e11bc3ef42dd87aa33a41198c6905b94b5618f88e90e965aba962c32d05320eda95ecce1014948ee238923aa4df49bc955528d88f21c6a943ce531f6e06dc79b44098da24f34afb923708121c949e5523b8b4a15ec97690b08caf1b9c32b520f890a104a906c75102220cf2905c11913964c228ffc5bb0d964a928fcc1111d4547c603f8028a3cf1e9cab251dd8b425a028b7cdb517e615245ee510183ca02140f448bfa4224832403c619117d140e2d685028aff16cc51d41d982da11cc0ec8807114e43242bf8719220145b61d593b68fdf02ccad385df0fdd449e2328444a1ef1ba43294d238c32348a683c6c7223216a468350f18dae4b1286dc7a32c9d431e0b38398a15f1b5484bc47b0b7a12aa848c6b90daa02040528702a11b0acc9e850678f8a02543e5471fa7861c8438f86c3095e3384159910c8a571d7c29550578baa28e2044cb8101122d92824c0e705ce58c280dc5d917553b6637984412d3e076c26a41ed83da02540d34dd59db237527fdc099050538fe2e586129ba31b5423b80c32cbe43b26e4c2ad01b60aa26dac5530259366645d923111561df427091189a471b2487b4d07a6fe4a1a681d4752cba242267ec5df188d33ee378830f2c8d339e0c49349051e0b32150c6a50541338e074934899770c0c16f4817902e28fc2dd8b8a992b5a7c220926d260a04cc8bc452fabaa14ba63cc42121e1312e14295b0988f341c2cf9138917f108436385a9117d3036af994b495ab174c7aa48c78b52231a566c6950e09231e27488c694671bbc9ea4a0189d610842ce851692471c8c38e854491cf120499f81db292d231e2a4850e917f136487848b3884255cc95c489990da2002448c16521ad221e3b18898909b16ec8b748438bba477240bc5b50b7228ca408c5b522321fcc3d647cdaafe22aa1cbd0c90f9a4b1c1cb480fa96a)) (q (ReplayFast.packedGroup 6 0x2c0c2258b41163a2c8c60c8437165e15745958d0718c52c0e39487210f2a19ac3cb8acf15a22c0c2ae8ad71a0e2b82225cc15042e112c57a4c078d761884355803313ae25944bf9319042e112c4cf49118d561acc37e966127fa0e0c3c08691122e055c3908d41070a30143c8866b122130160748a1580124432488c6bb0d5612bc1c1885b0c4e18840ab87211a82089c3ba87ab0f862444489920310c6301450a919b1952301cb378ca2980b301462f8c5718b6037424b845b09c9285650a8621182e31cc0ce8c1f0a16487a639ca5d1486108451b4c178c42305c662819d2baa2842633c96512d25562631cae117de2cec60a8b0498634be45304c0b8f8229823c0c7812cc21aac35986fd11b211ac30a4b038c462b945678add15a210dc60c4781acc21acc35587810dfa236613b94088f031acc35586fd08d630c2397c6210c465934571444b998e302c24b8cc48707112c397838311b2593c07482bf0282543497983c08e5f57cc68d444b870600cc46c86b30d7a1cdc355872f2aee1e04a12938d076a19cc1ac87030f221a441c2827900661ca435986bb0e6a188c074944d1b3a444469684cf13c225d42a089ab089626fa3c0c72f11b20e0c35986ab0e0603a415f814125e65432397c8d904f20e0c01983750c4219cc1c286912cc20c0c0748b031b3a2764187898312d231044ca43838f020e0c3974c3d8f7a2e8a618c85b147530463628810923b1ef45bf472f91b257cc35e86ab18c619cc63383bd1a350e0e3c088d92be618843558c6307060e14397891d053e0ef468d8cbf0d2259b44ec821713052476af988d90f02318c1c1872f0d7a1aac48e82cb061e579c581c8d92be61ca435986bb0e6a1aac31187912cda01140218049130627844ba8995099e150451a89ab137e55fc429491d91b257cc3558969077a59b468d472f86ea1acc355872f0e0618841898317077a2b0c5718aeb158a2b2c1e582850d8a4a0c96a8c1119360684aea472f819e01a43ba87290e6e1cbc3118721053e0ef4adf8d1b197e30443c8802f0546344466e87bf01ce0c4c64d8c311a1a45c40a9803b08b63334129941b2672146c25d840f1a151e0646c95f3123a5a045818780986f1b24ab24781923a1e0402e95772cc20c5cae54781ad0223643c0829f2a1a5982610cb0d17871ef45854b03853e1af439b8621078a0ed408a8b0314ba281c60a8a108f03236435e86ab0f0200dc02f89650596014c8d84781923a55dcae588d9123a5a0461b83592aee57cc35e86ab18c62f0c16583a104ea4c4c3c086730d220e14aac8d2d03de25123c0cc2118e61e046454c37aaee2364af987290d7a1cdc3558d2f076e492463182cb2bbe09d41b9815900e246c43488d27186e30f45375681923a236435e86ab2d0232f4abb95cb061e318c1654cbd997a2592b40c29f2ce70f14a124cb799ca298a61fcabf184f1ef455e491d91b21ca439b8c2707ba4bcc697811527f62364af986bb0c421aac3118cb7180e30fc13c966d0d2a11a42358ca3095e2474654966f892e2e3ab36c38526d94fee35986ab06261c0a672c7bd14c1309e46c95f30d7a18843558627196e326c13c83c50ce6309c11482ca984f23641c295f3196e09e435986bb0d560c5c0299559222255dc0218975099e257461380b31355236646c8cda999309b412448d991b22cd66728c9a91b34d0459a95f30e521cdc1e282bf2bbe0dac1df83a107be43d46648a1111b229e2664c6bb0c421aac31293f119924fec531966d146e4fa4257566d8c422974362874b1022290a9fdc6bb0c421aac9fd81ef157e2ae43a586c50f5a24242708631082a12bc54b8811154932ce67f83ff196556fe3108b472b7e32fab35d1ff15e9598635986ab0e052cd635986ab166a24e437f457b88e615ea672c3ff19c9597e31186250a6e111ab27c6b30d561bfab26cae90cda2b92afacbcb0cda2f32af9c66b2bcf1acc35586fca6831ca439b86230c4e0db44719340abbf1af435582cb061e0c548b855d593fe085c52e55bf97f6085c5754d298ec6195260ccd351a52125c60c5573863e2052893c6230c4a449aab1cbef03e62ae2a5fcbb9174e176c5e054938c42189c15d826f044d5156a97885099b30a0418f83fb07e25af47e84c41863e1d3c14082171fa2258419b4c3d837a06cc61e8c8b01f6310261bcc3d1a4e0b6c66c444b8c46189425b80b3086e112c61b54078de61104a344a3b94762fca9cdc6f1217d4c4e0f992ed83f227f28cdc6210c4a32dc3c893e91239465eadf8940a2e72984a038b44a14745cc3048607214545ce7f186031fbd42a685487bd17fd42a633687bd17f53ad65308a5d0cda297a389c55d25d1150e5a38a6302222f3a21fc6b10d721bfa0aec3df0e26150c8cd826b064e4e6c1c7816102ba10fc9c48165177e2d145f98beb14c22f34088859b03f23aac0d285ed29261ff25dfc7c1147704b45e347018e0258743df8c0085370a6c0bd94b8887f0f7c8cd815d02c200442a1826b0ee60c9c6978135076e5154afe829b087d15fe2bf8a41147616b45df443f8ee6090c21f9660904f209c4184713802255dc1ef919b064e150c13587731a5e4e6c3d490a903d63ad45e08bcf165658643a98ca50e2657d498991970da655cc27c84fb02f652fc5e480290b8a1b2411f824328862bec5e58ba704fa) (q (ReplayFast.packedGroup 6 0xa549798327231e09143b89471199d332e30c9204998f085ca3d4cc59d5636ac0cb8f50997f072c0e18f1e997b38ec0e38e0c99733d2c97f8f149953175c9d34c8fa7ca15e24adcead2b8a3d4a01bc95b191e32f44d991971282318c4eb897f006a00dc10b90ff133e50cc4e781f91d39328e0b58d3e991f256c4d989e90e92323c4eb8cbd00a61b1436a899f0b6a10843d6890909c221b495c82a12cba25024adc95b132627944bf83812b8e318c4eb8cbd29220fdc6204c9f9aca3a8c0c98e8e992f05447684c93886e450a4adcc93002327944d9805f006a0184031897f071e465c1c0895b002226ec2b7962e92b7250401a895b03de3a82649c9b3130f261c07b89e492d31b344b44c8f80721e72645c61911ae20947e84c7b8e9a2482639d66525a1319e21090c298cb56ac85a8901258d318e3ab960a98bf1b443244c5b808e011439c872b06e5315e02380430d821adc1804c4f809250ea43dd415097621ea626c4612d6d30de0bb832f2965197e17384c9189e197c8684c2d879a2bca610c32b020930761599274982f1b1c9da480b8b9a202c2e34bbb9776427c25d909a9777130c25f90988aff15fc520ca4117752cd601986270c4a2cd2164c0e705912e6e0778b788aab116c26e91df0aa91136078844c972f13a428b48d98d661aac46c870297132e246a184bb1a751cbe02280fb0e5d2e2625f84c31a692cd602192a694432e245cd49df9442443248dc5b10b662e5a42dc8ff166d1f862aa8db50aad1cbe3138625006647c2390c26905ce45c2164c2e91925093e1e883c9151d089e11383f3044e0b241fc8c96844f59841648b35049e089c3978b650fc2277c5ad872111b211ac42d4721844e093c4ef8b5b0e4218845ae82c90e521e5ca39891b182e2d2c2108b50982f0b2439487210f2e089c12787e104ee1a44a3989df16b6524c6108a1902be07e49f88b1693bf1aac39087b30fc219ac1138621049e2d740ab8ac90d9216fc9138b5916962d447fd8a188fc3089c127862316be18845ae82c90e521c843ca8b630cda1f84682472f844e093c16487290e421cbc3ca88118f7a2d8a397c2270c42093c5ae87470d8a261c4c482c90e521aec35586250e4219ac13b87bf0f7a2d6c5b18797171a2d449f493c310222d2a127d66113be1cbc1278c17189a2c343df8b04982f1cbcb3089df049e0b2439486210c4a1c8460b87950f2e09dc348856727d2308460e8b0727f62762610c6bb0d564f0c257800901493076394872105921e543358c1d161a2bd43398afa983b0b2439487210f2e159c3ca82770cd61aac02993fb061e2e3463389eb136e30dc4d14c178e5e59844ef9493049e0b243108c1d184230b4585830f15d2305c1924c2d8592188431190a906f63412610cbfb183f1ef45fc4c1d8e5e093c61082272996598446c84650e5e0b2435d8ceb19ea33c41748c2d21da12ec5d989398f7a2ed235ec939008e1acc35e83e123b624e2192c325168924e639b893898334c4c8724c0f87420efa502d5d72a6627f24b4c281238124d63328bb28e5f055c12782c90c42189c1158a05197224d46078c192cc2055c189872f12d22ba407b8ad692d30b2467a896512d21ca439095590f2e159c60e8ae08e5f055c16487291a0a47143974c198c42055c16486270456281465c824f126a303c67589df182e18840ab82c90c4e08ac65c8c1907c20eea60ec609192d30660ab82c90c422ae4aea81ef192d303e5838217158524d6502824f15de25fc4c182c90e521c841928b45238a1e5c34993fb171a2cec49a8c96940b28141ff8c9e940b093c607837706f60b24113872913062bbc4bf8a11168a0f848e28a79140a07bc39487210f2e336c64783132ab20d240ad8c64981f277c0ab83ba940b188c313824b84da092a4efc2c91669093e3118627044e0b4412789df07ce334411982c919d60ddc5a049df85921af439b86210c4659844ef83b5140a08cc5fb8a5f1832055c15f8bff16821d1c362831d06ee31ec607819b032e4bf260cc9df2cc21cdc35e83b52926281411986230c422fdc1648ae51682305e1bb82171971281616886230c4e089c12782c919960ffc64749df8c46189c11382d1049e277c66883a11999277e16882270c46281411989df12220fb455d8a5f03de327a044c089179d30466088a4314c616ac52b4c1198222f1c2dc8bf4982316cc2d68bce92732444a5942c98592089c35986ab0dfe09d449c4c0796d62c0e5a88665179928164c489e1046625d249cc7290e423ac41c4491182ee05ec8af46738e9a3042164c67323d6188c113862704f2092c33586b30d7a18843558911140a2fbc5ad8b0312722cec60e8ae102ae0c3c16482cb05f60d6c1df8be5a3a234ca581c9110c46089c3138279049628145ad862117de19acb558ae1183a2cea502c6730f22216a48bcaf107a229ba488c6730f22188c113866b10b62cec5f88b05140a2d6a3c0cb4b171e2e8c9258b66889720bc1564383a5a2594c9b942278c4e18841c181570f021c846a082270d561ca435986bb2cc224445f29341248e1e543cb815b2cbe245c6039559278603a40738313099e0e0c3949247122e1c843cb965f02b6189c31081571a82089c311844b17ee2cfc5d78b9f183210dc5ec855d026a04cc08b956327e1112e39487210f2a19ac3cb86210c46) (ReplayFast.packedGroup 6 0x463600693eca2db00348b64c95801a32528bcc00d2d0945c60069506a2d700349595169801a53ea88bc00d222d43ae00690eaa2cf0034b385163801a588a8afc00d2bc944f60069576920700344815139801a4efa888c00d2351441600691bea20700349de50e5801a50fa871c00d23b1433e0069428a16b00349dc50b3801a4eda854c00d27ed427e0069168a13b0034871509b801a4c82839c00d20e541ee006907aa13300348b14d9d801a36725c6c00d171940c600690b29ff700348bc4fd5801a45aa7aec00d22cd30d60068c349ea300348884029801a00a2038c00d00e13bc63d487a70311270e3968796910f270c4dc89a7110e276a244c2cd05220a3c0c2408d811a122275fc7472209328e0068733065e0cb414792b28e4331243da469b8f3e1a6a38bc7a10e2d197e390865e898f1d3c651444b8f3e112a029c31f00a50f662ed84c683b30f640ec4ebb8d8e570245fc5e7117d33f63a48cfc85431a741504c4b8f42312a759c74b2cf514962ca8524988f1d246234eb1ab925b0a753c6d7251114b63b3852c93af16b44eb4e9d8f524a02735c74b1a01246e2cd891a9cd31d0c9504e6788ee2492500c74d1401221e373888685071b1c14148b38d8e22ca1a7c5a5069d37f63a895529b5b1b1ca8b408f8906023a666c3dd199936ae129940e9a8718949464d3f89f259fa69dc5c31eb9191636886449a6b0cacafe4d298e9a597230fc74d0c3d349e3cf9430895b1b542564d1b8e8a59f2296c4f10a59296636a8a589a231d2485a4d0d8f425442685c5a52a8d34163b8948499bb1684b604cd58f3e56ca645c74f1a7d0ce63d0833898e756748184c638f4e52625cdc5b924bd2de61e492909543102c9f44a9f968a45cc5748eb317f12a761fc83f31f4d27a696b958c814b1bbc36a847b0f4e1704867951b0956089c9b18ce1099e437c9eb9687014a4f8244bc64b112d27961b9836b01fe52a24ebc751260d273e00681830d6e1204b0249c79b5a3f7c24b8fd49377012402284f7288d26ce0de81b91c3517f630085fd1fc1183e8e991c708c6183a4d4c8bb270644624cfc30f18f9264eb4e91d104ee1b5437784772a3603a411391752bee0c624c3c0fb274a49224bfc97f1b6a2fcc2a48aa692ff2a7c54e8551154125c636a8c0892cb12dcb2285d11561250629491209243039c92480c708ee0b8a091c1af02451f5e01580dd0fad231e1b492c906d91fc606186f707c249323f5d3bb06b516be22a845d2139044e3748d2881df03bc5fa85b114c503be2d785bb14ad001e5e482170e9e1b2418f8281000e4b44b3188bd118a43a44178399055a065c521400785022f2410b86c90cd6001c3e98afb01de20f441582a906061b4cb5940ef863e2f243a7938f066e4cec5e6837516a21d4c3f4400785020c7c5e482170e9e1b244da8bcf0fd64aac0898d01067a03bc132814d0732214c270882b2186372415684590346001a089c6c90cd60a0410b883d1056528415440ef8d922f3c4da87eb25560a0418f82170e9e26c4680833d04ca0534077819902261fc4463885309c220ac8618dc92821231e1f993728fd70a0418f82170e9e1b24484890712021384415883b21d2430c1548dc9055a340419e839908b209840cb814d17350e0e3a7828118e633541f783828e83003439991cd23311796010802503191466371829101420b2a288c1dd283903060a48122816b075405a87eb0bc9023e14b80c1011d12ce28c870b0a2110368c990e922050de6006807123b209dc3ca42dd8da21a1ca2d42dba522215ca754063881a4f7a030c36d11c60dba02fc7490b3e44e4a64405d9bfa3aec16d8ebe80a71d2cb454039898640ea006c97f001a571c00689e9001a26cc029806100be017403180390f3a27640068cdb2b622592029c053133d001e0038b78806f0f241bc4035833a06446c540338f661b841dd4013850a0b72008c74f257d003600689cf00221f044f240119366318c4eb8011138e12cc645800d139e00d401c8941232e3372008c033007200444cf80132bb226a2009c7a1001a273c63189d7006e25c4b048473115622bc69191cb12ca4ec44bf8a3513250046275800d139e165463189d70e9a1d4c363842108e2004c8eb80110cd624842f59380802300344e78c6313ae00448c689a88027108427585950e9a22ac45484e111124464463850f0cd626ec2a392ce8023352489e9608801b0044a1987410da6322c009918b18120032009c741002250cc4cf86d30cce16fc4e389b30e9a19ac88c88c3111a465c500400d806e017400680130072018c06489a9088a261a5ddc2330cad261e5dd8e691cd612e4733474198c6018402f805d00c62762008cc6300be0174030806313b2004401b8970802327943a089b3130e00444c947418e8226cc4bf91972c4923ee1c088fa9917267c21089b291ab1b2464546a78dde4e4a249c4211de1124619a8dc4891f1d4c3da444b8d96186410b84932186112c95589091056124446a444b891e127422586a689271b2c45e88c510ce235c4178907055a124c955449189220ab2330c6ed0cc133d62cf87490d9644e445d4cdb884216d466d40538daa014a678c6c50e9210842da953099bb07e47534cdba5561fcc8614cd18d9e46ba667c7690cfe1e4a259c6df006600e423d85c10965145e1998516999b)))) (q (q (ReplayFast.packedGroup 6 0x283296ac14502863a7a8e1c5972385395e0698e56a41f06349078028a59f3d742098028a47f13c491f953aa593003474e52c78ea24bba95fc3b921a54ace27885dd0af14a6e94d909a8e831cdc3a04db58dea4b0215bc2b7089b081411240c181e2116c2268db5018105560a7815302aa3a82956c2b105821322062c01d025e0312953c4a726914a8631e93f515421cea948c0fb295132fe0d88cbea51b0c7c08885e32419081e31086492b9a008c1039334a50313a4940429d8046007414e528997b243fc5c94c91842e3f4464892b8a50713a463d52818b6e31ea931d26310c9450e2df922291cb186c3b1854909d210dc4728893228536467488f4b033a3642931c88d13ad3ae608882171d713f4e7e68eeb03223dd224ecfd3093a36a27c7ce351f1e0b547cf525f940a2a3a926c19503223bea91cc31f06422c5a5b7cadf0b9e2b72556c3d516952a26a5291709493065c0c98ea4943f039c03849f7943e27dc5568a88943f292450f816916dd29260b3816d1491423e8478ab517ae17745f1521f808a011c1b4484f82ce176442752158b42280a863c04704da01c2281c1f10a0605a4aa688ae942707c40b38a13218d280e18f84eb02d6280c4384c4d989a1332908d3112471480e103822aa3fb4d3439d92630319475e8f085c4a383352421091c087370a041cd51bf96762ccc2e78b2ea37b1d343a88b3ea35f0a1452d49c193823eda852c6090c0e4292897cddf1dc206747e04cd38022334c861400796562b5c0038b6aa11f423c2eb85d317a5423e55885cf15553f2e3b596390f253b6676c907f0bea3eea76cc5f10c123f02680c375238933662ec85d71751333654d8ab50baa2aaa563d211158d329e7d48f87066a3a9264ac81510e131c663886070c12423a638cfcb0c063f2262ec009001e06325f0cf0d036e3892573c06f00d615aa563c8bf17c52b0604c81691a15279e461888d0965278e3178459265527765a4831d1635131e08884c693ab089c897435d8ea20d724e7cfff208e0cd476b49c58b0a061a4e0d4791dad26b63a48c5c933701941c34383863e0e0a4cbc0b31765264677083352001263e275847108424ae4282898d118617ac437849e931b10848fe92b893171c949734985813204442db8d6e848b1bd414a83dd048a4bcc66691bd010a0c024bccbe312ef1efc5f6496f87aa014a4b1d19507c61b047fd823f28e1246618f8cca8293091448c40c18292155c65380c092bf0ed49ad8737065e45aa11ac4f7219608d476c4933852a4bcc1ee8c57139d24be31087550e7524a6a4b81112b311b7636e945a923f057c90a49198de651a421e80c307c60c0414b8293222e00a40979584916f11c42d2857691631da433e87550f29228e1dc969d23a209dc18c80e71c4d226e5608ae7195e2b1a438c885106e1d440888dfd26ea144a411d5672a3d1fce2cf847300be547c34e946a8fdb1b4c37e426784ce567a385c7a50dda1b4c361469f8f7e2ed2340d101222d195611e86812c7d120e3698c0888f309dc13487ec872717940f2433b8ee21bcc3349407048608d4839848324d908d63b886f30cd232520d5c6cf013205ac956839882eb1d3c10b8cd9188234041fa9557106d048e23b93c301ce437c267404f8f822f72026c7bf17bd012e3d0963c800b11e420940018676000449f89b10b4e00ac017802d0e9246bc4478805108206ac1ff833f12f9000e03f818480030cec000893f0b7226c2000c93f067627744d885e700060004025804f005600c401687490e161fcc48489071202242c27088cd1112211c8748803116212cc5cb81a903561c4438c855703de228c44d8823116e31c43fc812302ea0014027804d07fe0fe41a896b9072608d434e869f0caa2f8433c47f38e921eb4365899c8e1700ac016870b035205949dd89c48e171d243ff88891162139c8e989c48a2b1b143f98ebe8677279c4f1833b0a2a1b4c4b187530f6a199c2df8593286600bc018802d27621c2c4bc898f0ea20c7c19e883f111a55bc259470b805e00b4385891f23ae2462385c02b005e1c2c4c588b313221f3e16e868705761c12385c02b005a05ac38591bf0351145619d802b005e00b44af86e12762199c4bb898d0b2616fc18f8929135a05ac385959a867724cca1986710b2616fc4cb9433133a19c42df8593005e00c4438892f0f9e14544e0883b1fda1db44c2833b12f121c6367802b005e00c4ab088b310e220bc1538303060a27544b786f121e5265e015802f006200b44cb8929135a1b3c9788871100a20bc0d58401054d24ce4d88547005e00c401689330e9a1b2431a88c3111a12cc2c98670926750cc9018547005e00c4016899b0ce2164c2598933240b222428a52038a8e00ac0178031005a1a342c984b3111620ac15383030ab147c618b8704a3b71b5c7a191a923150cee017802d06ee0c743a8833aa3b319ac3294b878d0e2e1a8ebc31f09d61d44458958f0679473601780310e9e18d28e0d37f218546fe3ff84eb111222c2385c70d0e1600ac016816b0352280c3fe51af89d622c24b0c33d12c20ab23f9c7f317c145763a4859f09d622c4445886d005600c4365956097c300bc01887470c6928868ae84a28d7b288448d8be0801b003435e4911801a24428d4c00d2ab1466e006940aa1b3003486c5199801a52ea8cbc00d2a69) (ReplayFast.packedGroup 6 0x57fa4eed23913b9249637789248c1f16f430745fd8bd217f20ecc5df03b141060809334a0671e44a014d3f81c24102385c6230e15261e37792168e2709c4112468f83b6261a310c76b0e25088e34782228a2b11fc69f44ed8a2a13b2204c6210811340e3a68d029fd30f8c888487b81ba21ea6a6c74b25f934963d490ce990334940da81c11901349669281b3191132c66a68cb1036a321a7e4c1bb037e38627e1ce770311388e0da81bf1c4535166a29644826f4e7409b4c2d87a630b2720ce412065227e670889e9c8339047cc4f4f83d2531407d802885f30be41184f298eaa1a3c3ca4f0fa4d248642a24f0b88ce506276fd68907753aa63d283b91f92063273bc7a92569068e6bb81a31ced3a663d483a512221cea6fdc59517d935466a881a31bf53a5658085d115ed3a2652b8a390ba2293a723c34506863ca244fc89f2219381e360820b1ff52dbe5b78ae09c0b2c2c5bf83d516c52cf656586651591271e5238a4f0bb628e224ed343167a0d6c63e84772d1112564e38495093937dea3f83ec9abb35746fb81950342366a6fbcf55033636ba6d4ca5725f2291a6d3cfc11ee206548414d959b2a3a8c7238ede9b2b4ccc7df81911edd36266c48d951eaa06647574d95a49a067c74d4d899efa3bec0c88fe69abb37dc7be81931fcd345e68b819518fd256e1d483e891d7513c77e46dd92b623ac36e8d8903463a2236ec19b03323572111c2230db935667038d59032e388a549ca931f8606d40dd8f0a95273d4c78e81c71fcd2a161e0901494d329ec5348a9300262a12532d5032a1505160a28fe8806700cc1df439b94ca2a141cd8a7a9b1b12e472a4d8183be48d2312c46724d2583ca9287550c4935ae238805e9aaf36340c981911ac533de67b8e951b2a3d3a67bccf71b2a064c6b54cf79b523aa2320ce0519ee067432044999d323c3a24ac499092a369a320cd81036e355a226c44d0c821b0a9a0c01f04954ce61968028a66b01fc1d281849f93055c9a64dc19b823f22999ce4703323d2244fc6e305721b0a01ac035113d43b623b90ec9caf171ca6f469b8e921a6a475c8eb12b606540d08d5a81ab395c06a53218ea61eda863c2e921f141666c78fbe9adf02b464f49fb81d20de2082c72d02091af635e895a93e70afca7049ef81ce0de24adcd6f12b527b64f689f313e227ec4b789eea0430fe41ff90209f873df40d78f409d1706e40de8e129c8f067c0ca8e8e9bcb3c740e78e389b8337940ce8ee687e34ea482c83f09b1f363c6ee81931edd367e86382f301d535866cf8dc10342067c6b04de19bc23f0a01ace8b006a064c6b040398072391a6cac191033a3652763d3211c0d37066e0819d1d8d2e561f78f969237540478246bd92361af42dd85a717294cbe146918c99370a3461a4b139626326a82dc05b00ae15aa0a1c03d02853dfe0378f7e9f4701a4032856e9eff01ac2b74f5f8b06171a780c4670816504a771c15b02750fd61fa905a9d333c040dd81af1ebd30be1608c2e9adf23ac74c81931add3a2e01a8e8a9b1b36340ce8e8c9bc337840ce8ee29ae706440c98d729b1f06840ca8d8e9d3f09dc50f4e839b0606747414d9f9f46367c74f40a18142028ca0f4f45a69a0e84b3442c385660b0c3614efd9dfa3d140cf81a11ac93bf66d195091d4505167bf81911df9037e0a280de858f118c22442b5856a0b1a6d4c1971b512d361bb8b4ca0b30fec1fa9058a64306740cf8d589b3f068c6cf4a5b8502296a806c6190c362fda102c20504553f661278a8286973cc4823834b20193cb635795a89c2f3cb475141479fc238d42618fd881c700b4018802b1ad1034e06980e28287010470b40df828639dc0a38ea081a7037c06940e381a6038c06d8da89cf300b4017802b1abd32e60dc8eec8b5f113c2d740d981b232e267bce791c6918963128cf6a63307147a44e0f807a383a983d11706dd382e0df8e0aa07f1344797c4d308fe111a793c03d1e4d395e06f903e997f038472b4cb9997232fc70e81cf1dfd035606a903e9e033c040da8f2ea5df06bc0dc81bb1eed3c0e79a81b51e0505160a58144a14b0e7439d40d581c60352101d3d3004e080ca0b4627a40608ac313873a9e4f010401f8f269c1f00fc01d8e0e84d3011c13480709e5b3e9c19a8f849e573cac24b8f2ca08b17d48524c9782aa325a0a1c14d0296050c7884a1f8086287a06cccbf25de06f40dc8e0a81a7034c06c80e11b7d034e6cf80dd1f3d034606980d12083037406b8d5081a336a40688e3481a7036407080d31aad0fc681283f1205d39e678d81d11fc105160a881451cf1039602180e500e140fe999932f1c8d3a06740903f20893a0630285fb2081221e44389589c0b3aa474081b71c0902f605e80ea8deb1bd433440d581aa38d2230c04908c201c24ccc0f1038e266270bc03b1c2d04ee07d813a87cb0bcc1f241dd83ba461297fc6d523594be62e78a4ea03711ac37e4d458ba6406a4b2c965153532ae655860925f132ae6a285f519554be62f88cb481530af40544e29807e00ec71442e785ce09a41234d21804e4f2a0e1ce2f1e92070c7894c9f9a42327a977cf071e9606dc7104cbf997e07240d981c51c1932fe65c81b1035e385265eca75197e06bc0da8e1a94eb29d465f8cbc94eb387477f81d11ea928365068a7503f227ba506c1f303de)) (q (ReplayFast.packedGroup 6 0x174c3df8bcf07722b5c9de86f11f4a0c1457d45ab8b561b4c33893110b8a474459289791562293c5438b3303e617644ec4b25956a295c59d9643183227660888eae92f3151c43585d303e63e946f388b98f221c12435c9fd14f20d7454d45ab92f2151c27585ab17ea2ad43a4859f0e2e2eb48e893a68e2f167c3a484eb0bbe468c62388a90d8a22245f7850f0c1710543ce45ab8a8e1bfc2e981f30b561efc5da86ef23a21c5a2d5c5ab2c12464c3df88b90c1613642ac8ba5233e1b5420a8e570e051bfe3df8abe8bc702e42f18b6b178e2f043df8bcf0da619c40c485c51486340443545e38172178c36986ff150e27649dc4a8791822eaa4ecc6ff0ce206242e2886ba3a22a6c5b49313140a2b5237fc189096e1bfc5bb8ab517c659141e6816d1eee4f0c1f546ff83121b4c98986ff16ea2ac450285d91ea91bfe2e88fa51bce0fdc3c88fcf0dfe1bc41f545e38172178c4358bf516ee2ad45f187490b3e0f34632486b92ee1efc2a38bb5157e1bbc8e885d30e2f2e9491890f317f5178e25b85e317ea2ddc55a8be32c8a311c1e6869d1a21178e9c9897709d61efc55f94cf2c362c3414086f1295a2baa05cc0b90f52178c27b817f22a226ec84f8a868e0f1d2c592469f863a1c5a2f1c0b902ba1dac2f18bc717822d443d087bf179e1b4c33883b90b8a3fc45958ad723a24ef45e4831d06ee2e9c378801108e62bec691883c8bc702e40ae876b0bc61a7c3698671077217144528ff123a246f48068baf17562d3c5688b230e0e2ec234fc5e3017205747e3869f17c62eb45ad84eb1f0245545f88b050c361d941e7823329ae2cea34fc5e30ac615841e286d70d3e474437793b513b21bfa2f1c0b902ba1dac2a385e30da60ee44528ff1201a46f44358be316b62cec5708bf117de1c1e3d084eb0eca1c1a435c6d3114a21ac6378b5915be2ccc5f38a4f277a0ddc9ba86f1107a2c04415948e98df46f433885930f4213acb048473115622a4444851318de044494b8a1898df2cfc56293bd1a461bc457745e3817205742a3857f18de2fd45f18a5716b61d2427585e3167531be05c815d0ed631bc1e286d71fe237ea637c57f017205743b585470daa31bc7f8c6871fe131be8de93a518de2fb45998be7149e044418e83770d8a3532637c4eb2c1222a4444851313cf1efc2a1486b94be2fa41ae8b40900f07a41d081e281731dac1df875318de479c18d85610f4a314c81085631376459c36988a501722dac5e58b8f174e2f2423786c7077635241c5948702ca161c57d40b98ac20efc6378c530ed61d4c8f390210ac626ec8b386710b26151c43580b914ae2e745f784210e0a201c59d486b8ce2164c51c8b83175e10843828b23100f19ac08889e7223102e62b083bf18de314c3b5875323ce408436988a50ac626ec33885930a8e12cc43586e707761c1433591a9100e0f1c1e580b915ea341c58340b98de202e496148078636164c9e9880703f20c6c2c9866b1a0e436c59f48078f46297468388070cd60a149f78a06a7a728dc58e81f921b704441ca81650716352635b870290d740345d08bf71a921b1c68388690cd6436c37e86f1161112ce5138b6716f63524210886b111212cc9dfc11116354ef6369870298df0efc33886d318de2dac5e38bc10b8a290c68091d1174d34060b5948d115e472cac091a515f531be1df8c6f16ee34045f153b991822eb2680c6710b261d4c3b58a5714062cea637c3bf0ce2164c3b587530ac6151c63785c523a228e45d58b6914062c8a637c6710ea61dac2e293b907764f0c9de89c91666293c5808c6f02221d446809440a77b58249df88af23964ef29e1c6d323494efe5779215140d4ef6ac08a3502d628429ddcb7915e14ee65ba8a2706ba2c6a6fdc9772c1222ac3df886d17f635245d245ab8b5637ea9dbc3cb2d71467e5f68bfb0e9a467a9dac9250d5e23024ecc9d913d646a29d4c4b50e054e9e5ce86cb0f5a241c444850f082a10843ce8beea74b1efc5b2519f89d6467cb0453938f7e2e028b3c6d30dde1204492916698df1b4c34391a9014631bc48a5167a3521bfa810c76b05ba1e748108f0e952301140f14a87a6d65a62539c9bb22cd178e08885e325f529ae5438a73152229ac9c7c6cb00a549ae2dc94751d7e2b8a66dc9ff142228dc66d8a5c9e53062c3aa86d124d6315479453838d8a2b8a9c0c01f2ced276634386930cd646a44ec867313454dfe4dd89c898df12d435c8c6f059525be4b78a06a6eb0c74a4b534398f62cfa935c2dd0eaa1e74930926aa66b11445bd53338d0e512c8d45301a22e0f9a807d00f05c54bf60f481e7298a14cc09a8e9923f927be02189ee85db0bb487c51e38be23f7a7e4c7730a8a1ce48f181e285c30b8417586c29e8354147e48f41036e39d297cc7530ae14ad60e58e30a04304c409a84229d9f0cb41dd4e0b8d5a1afc2574d798716432c24380c8997b10048104cb583223b3a61dcf2b1af12f86243916294eb32f453a8be10376382a614c477201d30966128cb518ee072c6144c25987632240df8c24987706c40da8c3aa49b44ac2e34ca19de24d340c38185074a479a611cc2309a532066408cb518ee07346505239a22227f290bc0fb2601444652b85d3149d328e39b8ca293cb1ce44f2487b889e21ea668c5b719a1325e0a58c96997b059465e50cf8f42) (q (ReplayFast.packedGroup 6 0x246257ec3cd1691224665c8ca085470a8c7c24175acaa05d20eed16f177215442a48bcc82eb07740ba903102fe2bf20bac5f916ee30442fc88910e023efc57e81dd17ae2b845a98bad17aa495c3ce8bef02ea2cea5a9ca570902564c49294b114aa25ac6ee48918bf22ddc0ee8afd16a61b5c60885f90e022fd45eb8bad17aa495c83a879d17de3afc48090e9178e10845ce847b10c2447c58291c7112256025ead0770cc2484a5b7c22105b92d4e3d38481265e2b3257ecc1118323efa4f1c293101917e62fc90a29327097c4f1495f851a00a2159d4432a361ae415994ac8bf317a42fc45278f4e46820eec57f0a4e264c6a490810e0207748418ac7173a1bbc8418b6f158e020cab88da883bb420c36b828f0f52423c56394b7228e328c4af927b03ba310c79c936f0a46405c4258b5317aa08cc57e4d498afe32824c9c57f0a4e264c56390828c03083416e45f98bf218047f24d118a924282293c527194232e42934d018d224cca65cc5f90c023ef2650d0810c0e3efa293ca4116ee42047df840107fe0fe4815905120da09d446e8f3917ea2f8c5eb8b3b09e2149c18f874b1b7131ce2d38a56866b3bb482e8335200531be71d81cf1e3d2c9654d90e714cd2c3e55e8a8f1506492c5524acd8dae45ea35dc6bb14c129ce58692011701133e37784cf23a1020e63e80ab0106134251fce0b096a5522501ce831e39279e7638e38935f28fc2ca8a4a934b028c05c497b973a16945f1496b973a026457048d991b23abc6d781971ea925562fa91e292632c2c3748bfc91b3236474d81931ae123660ce81911b3521ae376884e87eb31cc1fa8fb28d771aec521484f826e2b3238bc01f2946032235dca2724962862355c6b30d56236437e468182c246c21facc7307ea409a1d1c3a3037206dc73143a39e7a06f470c432f99723a120c7c6ef09a904de235870481b30dec1c08b0e8113022460040b98daa4ea2007c6bb21520e2a004c2270ac61dac2b080b9026e00243d384f7001e1d4c8f386d3181227bc0c78ecf0776596c73b839d065e0e8c46790cb14e61e5489686f901b21b0c4aa84872535063e4dd85aa801f002409b80b90ac61584007818f078a0c5418791870b56287c4b59311126225544d7897b134a02cc0f79522831f15842b180b9026e0f044e985aa801f002405c85630ac2213c0bf8d00801304dc3b58009001e1d4c988818f0ce217146378b25178d01d603a8fce831f02e400780090ed61d4c2b1856113de279a007c137178e04dc4e980b90ac2158c2d58547026e003c0c744cfa872133a0c7cab517c62fd438b8ae109d6167c3a48bad245a241c444850f082a1e745f78421173a171c97f400f826e2f1c09b89d30ac2158c05c85ab026e00245f184eb02ba04dc2a38bf516b62b842cf8749245a241c444883b0a1e10543ce8bef1676085c99d4009826e02e42b185610012063c2d583ba801302e42b1856107760c5418b85ab143e003c00480452411063e0228043002a005c4aa818f14e904de05c85630ed61a043d48a030ea61b4c09b965b23ce233c196832f07461e5437c86c3090e12144dd8028826f1a0450186710b8a02e42b1876b0ac21d4c4f786d307721ea44f38137028251f46898e7719424264a329445095e1be478041378ed61a0450187530ce2171463780b90ac615844f789e7026e29d42a38aa510d62ac24f3c7a9100e279c29990a4940702e42b18561140626ec683c5ab0789340627b87a922a226ec84f86af0d6e4dac37e4a038172280c2bf85c70ac6158468383c5062a16ac50f8d009a0f158c2b083c5062a0c5c6964d01808a3d0267ec4eb2cad31be3d49443293e0e8c83d41378f52158c2998136950f39d40d88f7c94071a0405c85630ac20f1418a85ab143e011440349e78f524bf24ecc16b10451a0634086710b261d4c05c85630ed615841dd85ab128a260c4ca89b714064dfa4bcc311062601c2427c9bb07791a0605c85630ac21efc4f583bd877a16ae18a831700e112ce340836c86fb379c81483ff1f490d863628cfc81730d845e380b906fa16ac369876b0ea6479c8f983610ac212cc1dc839d1e52480c8d28aa515f62cac56b8bc918320f4c10b8f8689671dac05c85ab06fa1b4c3a984b306c246945b58aa5174e290c57d8c19109d0df61b089e7178d0d862d5876b0ac225e43a991f306fa0d841dc8f292bd50d864bc86d30b5602e41b091a506fa2ad460c8c2d13b10df63b580b90b5625e436987530ce212cc8f391f309ee1e9c2b1856106fa0ee473b8137073a3ca454380d90086465a632c3d3122d2a1e54b8a9b14f2299c8e08ab889671e9c37790cb288a32821bec0b90b5625e41b086d326221d4c8f986710b260df460c854713b20f346168b690de243cc25943618ed61d4c8f391f307d20fac1b08d410de20eec879934b1d4d27667cc83fd11723ea21becc1913fa0df437888c113b10df65478a6f07960df24ecca9b152e1bf4879866b1a0e2ae21bec3eb06fa3a924bcc5ab13b2178c27b897893b316ac23d89e709ee1e9c05c8ab5077e1c6c59d93111832295c582811113b1279e05c86ff03e62a1c60885cd2622279c7564a87817216ac1df86ff03e613dc3d3847b0e361efc9888543161a27661e98ea5073a4dac38249798b9a16222f1c6af1a9116ae05c85e30b562a945e38bc103e6) (ReplayFast.packedGroup 6 0x1e940af934d2a92350c28042e18ce217148da81410da61d4c3d2830f2762055c15882bb0bca510c16e94d905c212d48f642e195ce316482d856b21c6056c3f482e120be1adc3b68f4488cf0c542d58a1f15210b8682f82df87420f9a0afd1b50ea639dc1dd40b7813e229405b8c590b8e15fc16f8ac702be546c35e8b9d123e4ff424a83ff29dd057e57382e102b6057c0f281e31b2a0afc98d42e195ce31648cd8f1f130e0d6a16fcd5d1b4e362415f815f13bd07de07481f5235216acb4e94e083eb527c50740b7813e22940b2818b18b2171c2bf93c5016e2f1c5638bf503ea546c5ce86cb1ad62f8a0fac141289e4d2468a82b281c7513c0749349293e16aa05bc8450282420a050c99120a5027e52b8ae718b2416c3d388a50142119c05b8753236a1cdc071809f0dde120461791950631038e986909f29660c6204fc8a520b6316457380a108ce02dc369933d18120b1c8da89f30ea61cdc3d386010e721cac98884fd0b0233dca928b77013e0b84517409f91b246d43a987370f4e0c0c3ba8319053e0ac461782bb0dca1be43ca85af06ea58cc524928b11ba3c9c10581e3186a02bc039809f01c6100c42f885d106620ec16f8af91bfa2bb2071c0e303ee07d40c981911ae6357c4c98d68813f027c5db8a51218a14a47a6409f9ab63a4c24b809e94a306745db8d750a52364a524cd91149236940c88d668c031e9c2c884871b364dac8d4916302b6079486e83e688cf4c447c840b78b9a202c36a847b0e6a4c4405b86ef0de21be476790e308ce12bc11882e383ce23740f140b788f61e9c88a90b3016e0f0493a8c9e816f0ac41618c9e81431e9c452817f02f205f411380a1236a19c436985830b0a02dc17186ef19da30bc2b5951302b60b84b2542e38da646d43a98ae718b218042b5815b0fd20b8417181e88fd30c64b208c2f07ce1be43f446018da6491c8f6876d0de23b8c1f3964081434f141138c5920b62294300949b231a3e8477e88eb26921e345b794d9014118060bf85931a1e05840b288a50a8e3e8454e8bf516ee2f5c5e384e90e9253b4570830f16762944300928c9a1f05fc2c985cd0daa316482d856b2352119c37e879d0de229465fa8b7723d22c1459d8a458d8a28f61e58052885725e4024842a945f0b8c0f348a5914a28bc09b856b02b605840f18a3d1b520df251ec1370ad6057c51e85c523a23e643824a3d9b121b747bb8ac6945f22942a381370ad6056c0b081e503c63eb46878671267a47142c9866b0d0e3f745228a3d145e4a0c5284fdd914a04dc2b5815b03c60794687933d1f5a057c0b08fdc9a1f295c09b856b02be31646878f909f5b1cac3c296990b213e468ce8f909a1f04dc2b5815f02c2056c40585cd0e6a13f48e88d4b1a1e236463e88610461343e80a8fe1006a343c86283fd17ae14a47d64fe19a660efa1fdc3fb1f811cde39a87290e6d3f76923856b02b6078c1ad80351a1e0ff40cbcea11b42065c7a34f918dba1e342c648a5914a3f7433881370b8a15ac8e881611f213f7652b93c518b204dc2b581611fba47447c84fdd8afe171c9a48d6108020ff47d948a5844e05f40bf87a71fba19c4369962d0b06161446081370ad6056c4528c5920b60b1c38285590e064dacb0786f108264c04b204fdd82fe04dc2b581611f7f0efc80a4fa182fe0efa77ac07f1d52295205bc7530f4a2b9c62c905b02c21e242b5919b016e119c9ae920e9be337c477a819d1fc13c7e5738f1e9f331e447c84f5787fa3d5a7c8cac706f93e1e1a981e89eef47441ad4f3f81d20af450a4f3d80a62cea794cc7d193d3c7e62c919b09a53c6601394649e1b19741578456865b0a64196820a8967531425947378e6e42a49334f01804e352a77fcf2f232908f611e8cee9dd30c9c9d74d9b8d5e1adc37e4bb79b362eda767c7230e561e52763c437247d395e58283cb16ed1e363d386af0d6e11eca7441c79e92071c78941c5838a1e347e743fba0a60fec8164db18a46147c78c4d659c323d2c0e98efe972338bc0e58f48970b1b4c61c4a8187020ddc540402d805a00ac6b245518aa22e12248cd65092236c25c2cb850aa62e42690ce571d8d081e69082069caf411472b4ec7a08a3f942f88fdc97171a2c34480708c0f181c5c54de59d8e3794a2b4ec78dde1344a2b867f1e5d3a9e020803b1cd907163c681c49d0b19fc6644e83985a3f62740c4cd28be134a226c431089a0b7273ac76d0f2e3996392836e9cc732ac2544e0b9c1606cca1b4e0b9eee06f4712478d9c164bbc78681c11e0d1e1e3c687870e75395e30185ed1fc138660e381cd1e292e2e2f68f54815302a415e801f28c915462a88549171503f607e8363027d2e567db8b951f4d382e0d981af1e7d37ee0d881af1c25326e3d3848119362b3210ec21d041506de7328f3f036e3f3a6f2c46509a5366e0888b2c8e672f5c55a85e117590e8e1d18de52c3d066e6d1819b1e9117fe013806081df03bc5ce45fb9dd242120e2cf55038a3c7a2fbc7270e660db216acd9b0bf617fc2fb8e3705aa3e426f3cde7140d366e74093271b363e7a6f3ca1907b627f22fdcf8f1d0217ec80e82d51cdd366e2fb8fa09ae31db44634d49965615245974cdba22e4e7a65ccbcf0a922f7a593c7490e8e1d2c5934ca199b6290a5eac6cd270505d6113817496a71d4c9ce49198f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd4a4384b1052649d402a89028e7f1ef45ee405380a62bfc938805317722ea44b58b9280a7014c5e1805315f61cfc9388af48e7f13a42dc87490d961eb4483873f1612576c18f8aee8e7f1b2c3768451160e2bbc2108b9a8e1b0a04681405380a6247c39f870d24e230f2386c96b0e191cfe376873f215e474c8d3947715411cfe61e897b0e7e29024bdc96b1799247e3de8bb28e1b2f3448f8bca8c1f26645c742438dda1dc4928861480a7090c02992710c1e1b2c237870d12d71d24520470d850a1e7c5568bcb0e1a55ac42993b68c1f2e3c5d087490b7213a43b183cb1b720c7c58e4053a4e22e0c1e586cb0b76014c59142438dda198442587690cd2183c228896b048625ec3a48a411331090e121918d164e164c5208b9f148a2c72556cb8f14830f2c46e496b8dda1da433486610c1e212c4b58243231a164c5c18b2307964e3a4cccaad2cea2d2a4bdcb51171e2f241ea874711b925ae5a78b83174e0f549324935926a2d3a46ec5bb11b922c61e496748d07176c576467d9202464c483879f09e2169ca9b464789e205ac2ed8af915d90b865e082e1160118065ac8b4f16ba169c300840684071da43aa92590cfa191c458868324ae09c41014827879e209a416c30f23765aaca43835b22163cb23bed5d921be261a350c2812ad51a7e2d3852f89e21d7c2ed8437234648fc45588cd0efa243a212c52f0cad0d463b38233079e472432b42e187aa59d2077c30f21e5027e1488c9a806f295c01b82e101de2f5c4e9809f16760d4499e8be322f228ec5e387531ad216846678ac7175a54ec5f88da71152186c3b1869f16b50d4601b82e1167603bc5eb816502fe2f8c2788a3b178e272c8da85a102220e846c98579115e201477683f903490b861708ae101de2f5c01b8b3b06a229045f18bf515c21b349528901232654ec68a8bac86a32cec5fa817f178e51d4088890706a20c9c1ef83b086a320ec5e384e914761d2c3cf8b5b0ece0c74aed833d19962fc4106864717dd0b8659d80ef006e0a3c5fa822717ae1ea41708be314820d44a5c8b5b0ece0c74a218ac70d362f1a1a8cbd717c613c45fa828f044e274c3d4816502ee05eca218ac70af21f444858ebf0e0210948f4434f8e961eb469389010d4254fa170cbf50e960a3c3cf95bb178e30445ad84e902221d9c97d8377063a20dc6a68699102903be6ee809f006e2f5c07782e112d62cec1a886d3044e274c3d48b6f17e60e041a78295186e0f8437892f3258a53e41c4916b158e373a1a7cb3b17e60e040968b9d17c611c45eb84f112f62b844b58b052bde2094416919310de53ac2bb834f158e1bbc04187032a2646c46e58197133243d46bd4b6f9bba2dbc0774ddd813e00dc07782e114762f1c62d95eb1a8f35cc3ce8687004e10a49aa879886a32e740b2817f17c625ec27894eb115e20149f381a885c300dc07793b1147503be01b80ef1a8e17245ce83c505c20d426a3cb9d02fe0d465708bf516760f148ff95b912122c1441595ee81df2f5c01b8b9d013e37745f184f10b922fd436b828f0d9603bc4e98b3b0e9647fc94f890712022b1c4239193194653ac0b294b907622d6c1e3876706ee0c7469383510a46351a6eecbf5051e357cadd8b0516b62cec3b383cf23fe241c4238c6d045e08cc5f8884b0e01369e8da87530f5244f4a5c876d2122565446c4d93958e228ea7188a296df1714338442596de1e74212802899331b2410b969d23a219ac1818c9925a13646239914b2a7535d61f08bb69ae71a1c16e87130f3135a645191b49ab7003461b83e11ab657da6b3c00d186e0f8438d93cd18ae3d726afc17f0f52003461b83e1290e356e9628c949aaf05fc8c38735267d047608e93169a2b171ca584d0f801a0a54406407b81ae430403d4373a9a60dca659c4772591325624384851929316e1ef913d16a6316c85a4c9598ae00a25dbc17f278244e201bc03716ed209eaf78827232100de01b809f17ae28ec5e3875309d219c42c98ccf17e2186c3b18b3b0f460c7c3a88c950f461d6c3b68b5b07921fa25b0c3bb236921c6b41887095f30c7c3a286a38f461a8a576c16b16c12b9e27896a2952300cc9904037806e2fd23f4c3210ea24bec87d8836806f00dc5bb47078c321b146934037ac762fcc01b8bd7178e30443f440378f3e027c3b687071fda0efc8f486190d8a00dcac88caf17ae2f1c59d8bf109d249ac18f8763252900de72b8b0518223cf2009c03707fa004a528c22f0cad28be274934e8e0f1d24383480b9016162a4c8c31912530ff401a41979aae065a16dc4f105b5027e04f8568923f1cfc30d884c91bb1c2442648a5852a5a42440c6f1046109061208ffa90bb0f2c85647e996b61cde1e495ae8d7b0ddc18e83cf29ed19e67ef8f79032637ba300c7d112163afa2c0c45d0cf2220427241f7878a40520facf430dde1b5c0fa81f726da5142294d311077e3652280c3b9261d125618f892925e90b86077896b295e37720afc31518b902de3e89308813f295c04f88a5016e3164573815f236a19c436985c505c20c6437890dd02b647b42b542e18f4a055c15f82b126222364a218ac682bf2b9c62c80b7013e229433886d30b8a0b8418c86f129c647b462c905b114a438c05b809f05c22b1c6598ae718b20c6437886710b8a1b4c0af87850df9057e37886d30ea6) (ReplayFast.packedGroup 6 0x4384a868a9c825f014c62783970186538cac5919507c6052426985cb099611fc17e91bb21be258c22b8303078204bc840907520fa420caa28f39092e148c5c94397806e17fc39f80370bfe20743f98e27015e1ef45e68b0b2b2e1d242dc83cb23ca0e5c8e88697106232ea40ecc4f14661bd405f87bd044e2f3440b8b0b17461d241e586cb0f5a479448481651056326caf78ae890231ef416dcb6317d62e8c1e4816b05b51fce3de860197462fac585958709e218023f4cb63179a3814b3a47d7a9b631322ffc69f0bfd1c3606186a9189e38f46f28ced12f117fe71f8a3301761a9c627876d1c7a46a48ed87052a1a0c64b1887951d9e01bc23c94170e4a239c2ff46f5989e1bbc2de8c6312060a34a58469f8dde399c36a8c4f1c7a4db4b4e467d91622bea0acc15926cd183e3078af4816f2d645a58ac909e202dcb51460190ae5a8a225cb8d0f2503be3b880ee85c303ec4b140ef8dea0522029c03700a60b840778bdf176a2e045f685db15da22bc8e5844b16f22d92225cb810bb62bb4454816b09e2112c600875f15f22d1a08ed0ab023a4b92226c28b061e5aac9b0822f0cae2ffa225c6f1195e2ffc2288b470ec624645fd4293886e186c27891a307b2364445580af04f62334528830081df1bc402980ef16ea2db45b485a7080e1f444858ebf0d3e2dec2288b7e81df014c225816b089a03bc5d48b5506421fcc5dc40ef82d6169c07789350bb6441c5bc881081df05ac2d386f10526101c2ed87d1220e4c245bc860101de2b22149cb4f05262de2226c44b02d611345d484730e7e1bc46578bdb08a22cbc1df861b0dce564456c831f14b62b72226c5a7044e19f420387d112164c2475f844d0f7a4e6c574444d8de2062c3b683bf0e1a1b443aa86870f3a190c6a093ef234e2934226470dab222b8a33ec91f0b4e1bc46578bb108a22c8c3b18baf0e960c7c33e8ebe8897014c5e98bab08962d644588bc088971c241f186f1195e2fa42288b33077e1b9c5f3948b15be0a041c1844b0cd6469c5cc42e185c22e04170803700a62c345ef8bb517da1a0c45791cb2b0d0b8601b805305c21c345ba8b6d16d22dfc34fc5a72a761f444858ebf16f651dc34f8b7c8e1b1c3439f816b0b4e247c2ed91070f7a561c585470d80a61c263de8bea85c300dc029877505c22bcc5ba8b6d16d21bac2d385db08e6101c45587d10c9623344858ebf16f61e7492b866116fa186c21b890f0cae4adc262825905b202c466a858085c3014c1708aff17522f4c14285a702d60f2c4118bb885c31c3438482e10b4e05ac2ed91072b0e4eea384c76d0e12169c0b585db0d06441c3e8890b26123afcac3897515862c1c11186871fda47c45c6470996020f2c9948bc10e9216e446e870917321b546048be90ec60dc459942e185c22d62386cbab15ee561c149c16b0b4e21548e587d1121a26b45d3405380a62e04029829316ca2f7c3b387a3179e13a41e487e9168d0a4e386829300a62e945da8bdf044e1bc43d383e3179e1f5c600897b0a9a2bac1e08281013220745fd86d12bf657b45ff8ddb086e0b1c6eb481d8b6e1084694888b1cd11f5e23786f1195e2ffc22886e717f64e6c5758c6919a11c360298b810e1a014c5868bdf176a02245398b65050a1bac93890c919d22e945ff8853105620ccaf788750dae2baa386c0531702014c5868bdf07961c343eb8c008fbf10843ef888d1cd11f5e5e78743168e150cb12470da4e21db45e78ba509d22d1c2db88e910e221443aa888917f6108496343718f460c7c3a88ff480a7014c1b8829316da2da45b5891d16ce13a423786f1148a4cd21b8d27106e2014c5a48b6b16ce1d242dc86cb0f5a241c41d92fb16351a863a486cb0f5a241c444890910da1384274846f084219cc75d92b90a1e128c26b825f0432153c40e87d686e3014c5b68af316d22dac1b8927116cd0dc62dc87490f3e1b2c3d68909105657bc565891d0dae23342378c0916fa10dcab5827b1c7a0dc43b1866b21ed0dc63b686d7132a0efc38291d50b56190c5bd405380a60a4c3508b9317721b2c2dd87490f5a241c41d837116aa4bec59743718d42014c1498b930d9616ec5dc87490f5a24245d483e30e1a0dc45ed897b0c361b9ca878adc8e1b1bc46578bdb08a2186c3738bd92a1e19ccb5a8adc8d43014c149870d0d422c0c45888108d43014c149870d0f3e0f8ca5587490b7230f436587ad12120dc44bd891f08de1ef457486a117f925ee37886d7061e0efca63437186e257ec3358673183d1c364bd89990d9616ec52087490f5a2424556870d116223345af861b0dce243ca87866b27de2b22386c6f10cfe4fbc22888b115921c345ae4aad91622d3a520c6f1174e2d44a538767064229045e586e7086e2ab43a3845117912ab64b4967915ae23248ec93ee94831bc433f93ef08a22b5c5e4874712d126665c788b1169525ee3788caf07c625ec36585bb13321d2427487ad1212241c520846f148a1144466900d17ee1b9c32b950f045e5aac5714a458d9616ec3a487ad121221b4210867319a22e6c33593ef158929062748bb108a21d8c5d78919164526663788ba71796114430d86e717923afc48488cd2a1e243cb5a8ad692f72e3c5d085b909d211443b18b9f1d7e241c48c8b1c92d72e8c5c7924b16950a4e37887a70daa474c23d85bd18c6)) (q (ReplayFast.packedGroup 6 0x22245e09329258e1054210879d17cd0c8e0bf95e1176e0f1c1f083df085e124c3cf85b915de2c74595898313022c5c2dd86cb01ee1d2427491690ece0c8c3d645b989261ef433e86850b72241cb35467da9962d8c5d1881722e60c7435045b98cfa0c741bb83510d0a241c8ff8b8f174216e41018ebf173d1a16444883b108e1a1233ecb4b0cfa496c8ff46a18d963532217cb2f17722e4c2178b54864724244808b4506460f14466829f0d422cfc101871f97762d02342c67d0ece4bec6368afb045e08cc4258bca8cfb1d2c5a58b510b7604445cb841508421e745ae449396462e9c5c18b4f085f16e408886cb063a0ddc6a643d599f60f146b343398f9e522216dc381085d0aae34288b6829305fc84f9102825f2d1c3a28543179e3ac4044c54d19f9014e5a2874b1801004e0298089002600dc0a4861f07aa2dd45b5814915962d9c04c86d32d4a462c097866b04ee1254141831916f6030c8ca94770d123cba031c6d32d4a462c097806282932db4370814909262dd45bf8b1b264a2dac3af8111070216842a6952b111a23e4b24878282931b84097c67d2d49018e24a917e80a702240098037025e1b4cb5283030cfa014c5dc8bdd00c6187c56e82ab1725018e3a1830f165e23ec57f40538da65a9433e8495231609dc181812f0ae6014c30f831901864654269806301de25ac16d82ab1679014e36996a50cfa089c3d2830f00a6170c1594053825e15cc0a480530ebe0ce437acb1d2ad22bba155c281055620948c990e919ad0526595812f02d62e3c57388af23964bd4ac394a702922bea342d6112bdd187e1dd90d28c1f2d1418f8ba32d422c2a097c6f50d0a1b4cb52918b04ee19f424a8bd32d7e187c307812e8cfb462c13b8c4f0cf91c3671e85aa825f04bc18c460f8da6462c4e48f430c1e38f48d446f597821a162df868389021b4cb15412f818603bc09791948cfb462c6768c091c7a46a454480631249183e992860e8ccb43fc5f346478ea20444a2083cb06ee21c43b68b588c3f2fac9258b58892b3e8c30a44938b7e43344828723006510be598837716ad02260448013006e2da45b68b6b09d20f545ba85db0b4246e44548889085e2dfc9df952a885f50cc5b3849316f61e7420a842e89271084217d2c716350f565b585bf293658b4911868d085e2d9c0bc8b7b0b6e04642498b1a84871d5c96d8c5e816f4e1caf74089802600dc05b83d506424c940448ba917722f745e98b2f2d7e0ce42d095ad022222a4444883b0a261dec6fe4089a64a4ca404482430c1e05ac2d095ad0bb622a4457883b112a20148e58495168a2de42958b17086610dc8558b408c1f1e8c5998beb063e04441c0875f292e20dc41f8815111a1864a95966717cd180645791cb100a22a441d84948bff4e6c1dd43218de20c848da43d5816e16fc3789655064342fc1dd408996562f345e08089174d0b9e3a8831f02d656b490a875b0d450abe3a98a9084430884a5140b7855e02dc57b8b0115f656b40b585a1115222bc41d88052396125457740b7855e0a1419096bf016e1b7ca1982430dd60f2c17385ff17a5090e5d483d5175502de1908243016e55a437596bf17a61b4c2ffcb3307960a143d1831f02221d4451a944110a621441c088332a5e2fac43a8be88487090c5c143d597662c8c3af833886432e9c5dc8bc10d0622bc8e5958717810b9e2d089d8855f58b42df87a3055e2bfc57a8afb0ce213a42db868d16162c1c3af854d15de0c7c30f42af850a16fc3d1955524461a340b282e706421bac15783cb2b02214c428888907aa11bc2ff953917b117fe2db87df2a56044459f43d58d1a2e7c5c986190ebe13a41b88b1c855f1bac14287a317460abc5fc432197522ecc5c18baf2b0216dc2108851111239a2173c2850f462e9c5c78bc90dd60abe23786c70c324524ac04243975655a45d3423d95a257bc5c1423b8c3231e205bc28517062e645c9816b09e211cc2ed885c81131d7c32340538c022f72009c0b71702014c01b8089002504a60f190f51b290226a71958b1c7d004e00980b7011208ec009803700a604a437786130c2a172c7bf84772d3a389c36a898723a21df47ed93df0d2a31f486f871f057a4f1a094cc4f0ee2195430986150486172c0b081292d3a389c4c38f0d017e10f4983423b802602dc044803700a6004c30a8c4f04763dfc24086ef14661a9c7ed80bf08ae009c1578c3503be530211dc481189e1bcc3b8925127aa13340948161017e10f466d82fc802700dc02980b7047617fc5b28b0d00262ffa11dc61506421bcc3b486690ace08f41f3839701762e34342823b19de0b9c1358fbe872f07a409d81e6847b1bcc3b48669047a2e347338e3e86431bcc9ea80bb090213343b48669017e10f417e82e104771da4342823b19dd0bf68758c3485c32e3430a423d8ed21a1411e414987c6030ca6281e705c207a2097c06309a502de01b8053189e02dc5b5891d170e38f434f91db16f649ac5b38cf10e1a17fc0a48b74816f014c01b812f05fa02dca71958b0e1a204217ecc4f16aa2ee4190866507921d242dc896917ba2b7471e91da816f0bf405b869f0f7a1fa205bc3e7189e1bbc2e588110c1e38f48ed860d0782020c05b8f0b21c20f5433e42fd8dea183c40e81498dea1a9c90c8a3306b602ec1f38c4f1c7a476c8d483c10e0a) (q (ReplayFast.packedGroup 6 0xa4c57744db8132044487f8d0b02ca136c2db8bd889b743fc367809908e654ec2ed88ab11520aac436883b09464bec20a879d16ba4bcc58344c588e61e84a5f8b8f17722f2c36786e704062bec149c3e10de20a4a12cc473158a2b744b38ad7159e2b943a881112a76176c21b86e7115622a467e864b119a22242a5854f098a243c32b8a0109b60964995460b8f42089c5918b8315a22e9c5d890ff08e2080c5d78af70d0e366cafb45b995be2ccc5e98b99178212c499485b78f3a0b7420a820d240a4b1a103d6bf17262c74a9d88a9111220ec96392fb082a2d2c3b682068b034a24597452f94aa3e8c3064069815602b44f994f90042007c03480670e0a1bb493c869488fb495c255847d224a01a488641958a5e16040cf81951d191606a9e8ed28a5f3d1c7d981991d4112561078ed31f6606746e6420f841e067c0d08d6282270ee414786e1228e482c9d8930d257e044c6214427892a4d22089c38908120af480a40638f761c94b094053806e004c006842700a6044c03144d192622c2c5748beb22e62f345d1827d0d9e311468644b195be2ccc5cc86651781124e1fc8fa4889b35841fb82d8817702ec36986ef2d4a45fc37e40b78d9e09f405b444b9b163d6424b8f5a80a7004c029803700260034031842787720a3c9d8930d257e451c0bd84952416029c204c389080f532c1eacdc528da3e9a1a7cbeb16b203dc5e0432393963bf216cc6dd0742306a119c5bf02fe488a089cc4f227a1ea408942038d9e186c13e86e9016d020e3778c7d1c4e020a089c295186e030c3f8823f0d5245aa02fc61b0dd2012a029c0c30fe2465426991131b35003616c8053001a004c1138bdf13d6080c1ef832722be0ec45f6816502ee13c437784b100be1bf43818b0d0cd609dc1a786c108ee3fec8a38ba5078a0aeca75949d1c0e22ac5ff822f119a044a101cc0116ca03dc5e74053801a004c16c82270dde313c02f83d50e12169c3de8bdd168a014c58584f104062d8c1ef832709620ec48c588c102ca09dc191834f08ee2e8a101c79f0ece08cc5fe94770e0e2fe202fcc4f186e1fc402f820285b70b6c588837b16610f566ab83c502910d3e268911d23010b660068013006e0b642b9869f1c7d0c8ea1a91fe8467186c18e823306ee0f3ca3042d98dde1a7c6278e3d23b6046c1e2808302922f042e58b9915be2614599424189d22e6a101c3e1296e45543f883c5062242ec91b40b184660f3c18e83771091017e1209194801b004c101805f01622ed45ef83e1001a0f542ed84f1052a1ea45d285a5116e22ac45788cd100a0b6457583c5076602649cc81651ba60fe40d342d9ad560c3c8dd9487089a0d6c4168f2d2d0e44ca0d4c327023904be14d94b90d724d5c9e896468163017c101857317be2c340d48bb50dd6176c23984f10f4254ec455864b119a04bc57582ab1a462feca3b8bff0a5e02c2097cbb52a7622ac4548889119a192c37585db08e613c45a387a10ae61b5c5e7812f258e300420a8c090f3a2ffc5fd900d086e243c32b862b256e0b646c841a99d622f3a044c1110111017e00981a907c230dc14a8203084e0ecc1e2816502f60c8c5d48add08e61b3402f4323a46e0c6c9e694250b4e1e84278834f080e1f444858ebf0646260c59f840900510c8e485832325561d9c564434f89e2169c5918ad1169e1b343b3834e884f4e6c0d4405f80be2ee21ecc3cf0dd246420d4c2030b4e1e84009803703522cbc5d48aff08e61bac1ec8add0d9a4aac182827d1212433c46a8bdb28ee2f621ecc73f051e1d2c4df85a70f4215cc1ec92a51d7e1a645ec82dd0eaa1a1c111820d23e2112c5dc875b0eda5afc9c28b5487b3241c480883b232616e45dc41a98b4e004c01b81a915de2c8c20388ab0fa220ac466890b1d7e2cfc3de8b4505ba0f641068ac50d9a0c1413e82a887b32c8c4c187550d0e088c3ce91f124ae112c330876d0b6d06a60d483d90b4e101c3e8890b254a1a5c75f88ab119a192c3a5968d0f7a2fe4a3b8bfd01622c2a1ecc5a7080e1f4448592a50d2e1d2cb468ebf2556191445588cd0c96176c23987751812109c5848437121e195c1ec84c504b2035c2c044278eea169c20387d112164a9434b8ebf1152222445588cd0c961d2cb4684f101622f2c5fb860b258d02c62ed8473086e243c32b92b7098a096405885808353169c57b81a915a21b34955830504fa242441582a9291e08345d782dd123d06a648f85a70352109c95241a98dae0a3c27885a71202242c8c98803084e124c6048bb10c361d8c6938b4f29722e9c0b28111173653240d4841508da4b72249c901232613c45c194eb02ca52e4249442793561b2c3628b83175e1a1c2ac8755084e1c322dcd52125f60594a5c8b548b6f1c7c58b44b18d621b5cada432392161d2c952869910c9080e009803706462fb4af08bb707c20f7c5ef8b47176a2f3c5d28b0d16ca150c18e83770ea203dc97d85b706a2300441f8bff111a080caba8b96885f1b54258433995922bc4af78b4a86471e7c009803706462ccc5d58bd30e961ef45f5842f0daa30245f4861b0ec62f0499483392c2a2d6219cceb1085e1b546048be916660f7c19383b102ca16e4a3a8ebf15be0ce45f345b982222424483890b119a2224401890f258e06a43358415012212d48d3442f96662e642dd91ff120e) (ReplayFast.packedGroup 6 0xcd40d581f90bce19f417e43358356027c36981f90bce1e940bf86a1066a07742b483390f5e1314a6583891f61131611383df0d3216e485a92d70eb61dc43e08bb3179a153c5fe43398ada0ce2218c3b90a560ce6a658389209d0cd60d581f90e0e179c26282fd83ba15a47f141218356027c36985e70d3e0bf42e2812086431f045f54121813e06ac61b85e703ba15a408c812085fb027c61b85e70d2e07742b481191df2090e3e091728357027c2f38671048606ac2e240b18dd202c20d5c09f048619c42c993b1090646d43a981f90bce364c246932905fa06ac08889d7110a223c8c988051082069497d81651b4e2d648d18b4e83574ca41138bc1174e2f2c0d584730aee0f7c3b6939d084a22a217ec09f0486179c9d8848d090646d46c986710b26089c36987a5186e1c6c1f086f1082204649de8c570e821bf422891cf0f0e0cd42db83f302223b52121d3b1090619c436987a50b821a7c3508c5b0356275c445888f1056210497d833883572bec5d38b51179604be18e837706a1027e121809f025e2cbc58d8b33163a2b9c0b58602825f04bc027812f0486027c0d58add16da2f4c0b58b9308e20c7c8da848306422f6c57f8a350b0e215436387d117b24f8c17e86ef175104be121809f025d0bf616e82bb21e504be2f385c50ce2136a04fc09f04862c742d8871f165e1e948da848307762d045958d4909d204bc59185d511ea225c342412f844e12043778527056a30bc21f82dd0cd64d0a04fc09f009e027c17e812f0e1a275c442888f21d2210451a95f11bf90bf604f81f90bce07742b4939b07763ef2097c7c116fd04863e0854a813f090c36987a50ea619c48da848306420eec04f8b6d17262bfc5dc831f146a1d44088885310a25104270883b06ea0ddc9068b55041a1db416e879502422f6204fc593044e07e40978b6b16ce26545be811113ae222c447864b100a23d40d28b6902ca027c293412f825e1cfc2ea8742825f0c7c11384810dde063c6768527185e43cc218827b051a0a4421f8c3505fa19ac0b2858308260e64219885310a22334444812f13ae1c445e590f715f51d0e3a189d70a922214874887f146a1a145844743971e2f2c57d88f510ee28d239fc31f0f462bdc5d38bb1146a1d44323c4e928a9090e2f3870704862cbc58d8b33237e13c42cd816b0af2180e45787c123962d14ac091b515de0b9e98a83ba84871c1c121804f17a62db43a991b507762ee423e96bf05ce2ea2121c7070486136e3e084db16fd090e3a98671236a120c2c983bb265211f445f93150b6e1d442a4824306ba180c3238b008b6f2f2c5e085b7174d1c1e2e086710e0e1c7e3e08b448e0f170433887070e1b1f045e647078bce16b4088916f0ad218ac77b46a396fe0f2c58546a189024e543778bb7031e1cd48b686c28d3f05fc6ad45518aa2026456946979a1e1a5c563469980b2015c1c7921e8d2f1b7c65946858ec6324a33ec59b0b5a2f02212c73909ce10dc3b1889511961092332c857291919162cd85ad177918ae4e5811909fe435a305c1651b4d16de3b184370dce16da301cb6b16ea15241ae424396d22eac5d887630485153e21b854e8b732edc45f45b788e654ec91f88ab0c064dda2c0c29507c2357c1d9454f93ae4aa487742438b36090a0d5cb9316da2f4c18f82810355137e22784de848713c418f816b0485152e5e691730b5a3bda297c3df176d14ae1ef961889b72fac5e68cdd22b2275a262c5ad0b622e3a246d69d0d261b5460486ef23a2048c23b92c9063111f637784770f4a46d40ab8c2f23a10aae377822722e90a4e5c08aeb063e0a040b5839910ae1232121c6a30919081e3718e630599063e0218049031d06a64aa8844816f2f3c5ff84e90ec62e045a38bcf0f460c7c05b412f9112275c5b58bc917961d8c48c40b78ea2498a044c5b30b362fb203dc0370026003402980b70ce21a341198113035a090c3d0811d09161b7c04484ad18fa11f4297812f0712532c0d485a120c23da48328e4f089e12ec03d41a9a64a2f345958bb917922d443af93292a3102265688ad70b42022208ec207052606a4a6696bf023a16020d4cb8f0b4a06a2149cadd15ae2ba45678ae30bb6494a121c34f096204bc29784ac840f2ebc5918b8315a243fc5d340b7801a004c01b823300a6044c2c985c30f621ebc10380690526090c3d08473011206a4b5f811d17ba2cbc5c9858101ee044404c8b551a160f7c0b292f3258a2bfc93c86eb016e009408c8c02823b54ec2ed88a9111220ec44a84c50ebe03dca95852b022210dc58e8b1716820aac1ef8327023a2bba262cb4522e62e8c97d809905562d8c6859583161506a63d09325179a52fc5c78b2b177213143af93292a760aac4548afb112a51dc1f081a9179254645a8408988e64c9456e8ad715d22b142ed808884874c9456f8beb16662f4c5cc8bc1096215340888381265211bc04c86cf0a26222c447886d1082128c20a824285272ecc5d58b2317522e0c5688ba701ee044404c8b4f2a56342c193888b02ca52cc415823d847a2bda103c00d0f5e1ec401b85c30b26004c119805302261dd46048001040d09663ce8ae2840f1dd43d485b90f42182c2398259098a5afc26d8b93040e2e84a9d85db173e1b9c45586c91a460a4c57a44db88e61e8436784db165e2d042ed86e70406)))) (q (q (ReplayFast.packedGroup 6 0x15142d58c0927a20fd449291a92d390fd636a9135095d0d2e1f383f313810d0e1479274849b004c1a581eb00260d2c80a824d181e53141df817f078a20c40ae834307ea113480a83c500260efc0ae824d181e0d0c1a5817f298a0fd405c85ca87eb184c09586150e0a16c42e5875901462e2a1a1d015049a303c1df817f078a201c42e80b90b96132c1fa424d80260d2c0f5834300260d2c80a83bf078a20c40ae85310e0e21740f3839d058a21740f383e10dae04c4022828f02ba178c30a824d22a214cc9ee820b0b96129ca1092ce8687004c1a59015077e20c440381e5002605741a187068a5314a4308485d98fa0d6c67d91d104610d2e1a59015077e303c0bf85c70afe0fd21a5c0130e021d0c926912b032a15fc7ab434986b64744440870286872f941ad415586860d2c79b8349202502d61a8942d1ea21e62039c0130bca160428d81310a66518c9ee81db031a47f4068815500e633fc6758b890169212676d8dd9033a3eea2fac5f511b120fe9268d94906b493436e4831a712046a3dbd1e10f6a1edc2e286af071520b6a31873a8aaf155c6624827904220d2411cdc10c1217c47e7481d833a37d205cd6470dda02e240bc55d0f352046004879a81731fcc05c4803808a391c4c447f38d6231aa126c7030e0a1bb412647f19cfe064478440b98e0a1b5c05c9401059517d62fa85ed19891fa60c98df28c171dcc29a88f30a7e1cc439a860a8fbf3d7c29f47cf808614f429f96370e621cd405f47bb83c614f495690d08f7343740f281e307ce1e3463e82ab06b50d16132825f1ff10d0e1a5834506863c923c6c99f04611dee10496028ee3197466443238646066a3a2c28f2ad9068674a8b04833f06840cf8d4e8e871dac05b47118c461bb43054577939a2fca19cc15706b601fc36985e50aee0ce404686f10e211d0627b853d0a7e1dbc47e4727a1ea4c440f181e50a7a119489380b70e4e1dbc80884450d86008401282f12d26032239fcfb11ece06447684711a58244741f3412182423b52386c38907f51c1ea6581968d331d745af46978716003c3c6467da72e5aea32fcdb71d7a06747c6464b8f525882305c77302ba5522301cded033a3bca12dc25b1f16094c7c145b9833a39f22dbc02920e61ee2082c53d0092426a05fc43b017e13241468104845b14fc27d8739288a59a4754909b074e08b410545358e3a1c8c29f4461a7ae088c2304531a99606521c3c13502560e1a0cdd0591b1e066a0cccf4b03323a9206cc5350a61022604480d9169916c609894630a663a64aa84581826a1dcc259457783d2079c09895508adb361c0ce8e868aaf155c6b681931d2d155e0ce81911b2d153e7b28cb51f5d05566a98dff033a38b20a6cc9702aa05322a5c06701910416839909d020a00a2295cc13193a0674628451d804e008c63a8444835706ac78944dda55e36d406442a38ee60a8a175c0e905d653a20a6c14d1f61054625f84b91c8905360a681511d55136e15d865f0415131622d84dd23be027a258c07f031a005c218448d84c6578a218c0ed213604c40c643518ac6158403843398bca03b41f38f4e824b0494709403b807a00ec70943359f6e3db40c88ed6863b08c4b5642fd826a081c0f242a3826a4c748a9429385263a8c0a78fbc8527054c0a58edc840f04d41f19634835739ec0ce8d7c834b368c1518f96824741447d3819f1d9504867da819d1b9d04767b08ecb03223e9a089ce010322387a05bc11b02324c44093409f88b6155a044c0d9164101ee0748c1d0951014e033899a806b29241fb8034809b1474ae940138026003402687bf168d0136009800d009a004c00680530f7e2fb403d8ba5013e237a03dc053002600343df8bed0bce1c0403d8089016e0aac24640b7976a54ec04fc8a91112275c5e7407b80260034029807b0b9e25da03dc013077e003402980890bce1c043df8bed170213c4149831f02d6323c1e3920729161bc42284053802600340268013001a1efc009800d00a617545da89eb0f4e089c0fc85e7179e30442a189d7111e201442081a525f605945b2933f0e461cacaca915f077e3a8a029c013001a179c0298ba50e02027c0bf96b1176a02dc586807b15d606acaf7407b976a0a3c36b95bb16ca0c741bb835100f502de0bf8580813f004c00681f9077e3f02029c7a7002600342f3961d0e021b5402986a1179e32e45da89d7110a21fc342807b98122ffa029c227002600342f38b8118222f3c65c875113ae13a49468885111e0834874884105ba28d497d8bfb161a186410b8861113602da027c2170d920ab201bc6f105160c3c1034013809e00dc03d90d3002608cc029811321fa12c48da811c809f013c38f804f02422ccc2cd85e7013e19c42e28b2f09062d043b193b10bce46fc599848d164635247634121809e027c38f86d30d3e2bbc3d286a116461bac33884832762316c2e08b41158a2c5c4138b1c809f0484091804e8357448c87341238242027c0fc85e702462f4c3388593276246d42e28bb9091a364c0888ba9237222a4457883b100a4bec0d2860b16a9048e9d88add09062f6c369869f18b62bfc5aa830504fa02c63b280b082430bf419a81210356027c11386d30bce1e942e281dd0ad210c43e08beb16162ba45e6827d06ba2ecc377944323a25a7464c827717f222949c5812285fb) (ReplayFast.packedGroup 6 0x1a42af855b005a02244e582db0da6038c20480730742531409281578de225e4381412580e60224009802d006e272c16d806901c610241d094c512220e941dc83a702ee48bc2a381650f4a184c2c987af299604841a7812520be14cc4164125a64a1b4c2f187050e060fc4385866b0dca04945748b0b060a1342092c1250f0623dc478882b119a229c11e951f0972194c5e541258ec21a62039c013005a00dc04489cb05b601a407184090da648bc2af855b0a8e05942f387a50bca0eec046815702be521c16f94cb092a083c3d789dd264a0d3c38287f300e619ac1659101041a3aa43ad812511e21e0c5e6860f16fd049641c94bd066e2caa071d22f0abe156c1a59349141e0ce42d58067122a4b9c3ab886a8113004c016803705b601a42ad93110a621c1c2e1835b03ce1e9436986ab01120c7498694f9015602b4a7086ed0042007c033884f08520894b14408985d64692034c615006f00b40098125002600dc01687a50da6022437780690ee604d427b90cb09024504277817902fa10ec00785b7222e1b0c10491f480d3004c01b8135011207ec01686d300d21bbc3b980b702ba1e9451d80e325264ffc19d817b2a9203b4392843882f723642f88cf681c704d430585f4811302240098037005a1dcc09a80b702ba1e9407184f7228213bc67c92931476118c00785fd02f6059421581a91db20eec3d7939b0e76590418d83c7177e07e45bf9173072905ee3b984f709de04d40f18fe91af1038e009803702ba04d451d80e307261602071c013006e05741f180e28113004c01b815d054623cc1f18088806f00b40098037024b1b4c1554037806e14a49e2817a8113038c51d4037805a1e94009803721960934369806901121c1c87a80b7262207940f187290a7a4cdc1cf84c8811300b40098c9f0f6a1c7405b40698dde1e9404181571e8653a48e8807b056500de0168013089a43d401b86dd032e327c3d882ab299500de092844d21ea00b43d2801300d214cc01b80090da602241dd8c7d03ce14c41ce87af0e761acc80d86aa811300dc233802c806f1134009806921ea04ac022802d0f4a2c4c01b867d049a1b4c3da92f919f24434670945d0e1a022408e40379b2a2c4c370930d055633e434b85c5063a00dc51d4069889a43d401680130a36053428e852b18fa19f4690824d0aee14c439f86d30f5e153c656845b0fc2228443184e5091601a2295c013005a1b8415585299a4228ea28ec44d21ea00b400987b70ea634842bb811c824b113487a802d0026146c38e872d0ed614e428e814d0da61ed423383bb18fa3484a5985770a9e1cfc656845b0fc2228443184e50916538409244678da64c3415f91a5063911360168013089a119c05b8197193e2044a654467802600b4226871d0ed61dbc28e931108ce14f228ec76b0e0d119e89a86d30f6a078c0f2851d08ce0eec9e583e10a52544c07390b9022d14a638280b508ca1a54010854a88cf1b4c0f181e5261a0f9c17a872727dd11360f181e51a660c741ad90dd0dbe0d2221cc24923e910aeb1688f319f24d221fac233077624121a5d22f295d0d161d083ba85b71dac2ae92cc85571dac3a9848f00121e5a134d0f513964c4408d806d0e81022616d85770ba20222126c76b0ea61e5c00491d72641038e3e086a301c505ee5df8bf303f2532c8b98ea0824b28ec3e081f929962c2c57483051f29038e3e08bb316162d145bf8beb0cca23a205ac7050e061194376844480771dcc09a90fd0da61c1438187b50e461c948fa826d235621ac2a0402d802600ec0f58013007600b40958045049a02d4b4d8d06816b004c01d802d21ea04ac09a8045049a02d4203944f2d3616aa05ac013005a43d409a94cb023900ee016801302560114126803b0e021dac00488ed0a761e642328d0680770934009802d025643d402280b502921c0441f85c700763bf205ac02d21ea004c0958135008a0934380883f00760f541a58311062602d201dc0e9289e0c5405a402d87ea0934016803b02fe05ec07183c5100e0c3c18b80c9055638fa071c3f50c2600b4009815d07ea20c440b840907ea00b401d817f0026093441885cb102e18542ad86ab2712122c0ae87a901be03a4a2792a701c601ec1348315057a3adc3c686f91c1e466ca658fa71c96413482a904b197e12ec1a292988077004c016815d07ea093441888170f721c1a016c3f50c2609341fa8439077e004c41880df102e179c226948119c60f5430a855b0abe00b421586a714660d2c21d81df0b0100b6424802d225e004c27b851b035a119c1a08773228213bc78789791baa417c22a81df01a200ec12b82650cbe3784a298770807700ec3ed8c2b0fee12fc0924467869602241888313097212fc8cd8a1f1ca9113612683f50872004c2e586d5271218542ad815f089a52d423b8e272d3a1a2c8c0444d877e004c12683f5106210e49c486150ab6113429585e501da205c204858108ce111438894770eb1119e0ef89231f921c44471415f862e057a226c0e902be513a21cc3bf002620c40f18529193e1e3403e87eb0b964e249e889870872119a1fac013049a1c043a188110f36158c2b0883f07ea05740bf85c70afe3bf4475905101d216ac134880307fe570a1fac83f07ea3bf447580e926920c548988c5c87eb1dac2e385cd09ee05f44dd85850daa)) (q (ReplayFast.packedGroup 6 0xf440eb439fa5e629ba1c9d0f5023604644e58065003a13fc99f80c714e90d261a4912e80d334ac03481d303723faa1c3c3c114c90dce24095bc84d741a4838826b1ffd0db683584bf1ca50ce61138338869f29c453d894d14fa09d453f41c7838e06d40dd8f0485bf071416f8d6525de3c1a1a5cb7f07ae2d8a1a4c1c103aa38ba19cc1b726c601f2197c32f1d5d0c760e08d64862f0c5c18e81cd0382075470e431d862e382c7aa81c91c750c5e18b831d256a3d2a18ec1b5037e388218bce0b1f9d04f61ad813d14e90c1e5f0859080fb01f46f442fd844e160c73b42f98e4a270a177ca5d146e19cc52142eb952e0bac552413d827a33cc09f42eb957219cc55f40ed81da08920eec5e703b90b9632289ae84bb165412e42e38f521a82155c2db05550b7e0da8e18858317a44aa42bd862e2692158c6d719450a8e39589e485270b946cf42758b7613b2135c02f132509763a6898e849b465c2c5423d8bb648fa116c59b0a05083e3a6898c80131574004400381f6000a104c2bd272101ee074807b2539081e68b8c9c83f712ec26f41f58df21fd20f3c26504ae09747f741cf950229c41bd8a7683530dcc1b641a186d24f3c124419f82c6306c0de81cf03460e8a0b1c9e7033e35420afc15f02c64c64789418d803e005400e829122d505f60b58a8c82f707e45ca41798b8218aa089c1131c5d058e0dc81b31e09057e7db8f37035e3db2095c0cd2d4e032a094c7e91fc5049e38288590e0504968ab9229044a009c21440ed84e64fe411540bf8c461e9c2409302805b00b45464073abb211dc86f84ce80771dcc1b7402d82d62aba009c5a100e5003e009802d0076003c2ae80be801f00ec007801301da00b4920803a81db00248da400f805a00ec0b0801301da1dac2ae874300121e3c3c88561107e003c77e807f0e0a233c4fd93d102ba26ec0af400f802600ec0768561005a1e3c2ae876b02c2171c3d384f71376003c092827513de233c1c38f86824b03b401d88b9005903b6016803b017f40cc340870480d315b4790403b8c2a004c016812904ea0e1c29e80490a6a02fc07380ed0f4a00ec3b58fcb0f2614fc6ce86fb0e6a13dc27c848f0cb201a40428ea91fe24124116406983ca43743dd931a807703b43d28129017e039c009802d04ea0e1c29e80490a6a00ec1c48a2323621dcc0ae88f32252049c29f873500d20eec01982bb05624ab42e287172c6e3d7438540ed817e004c016812904ea0e1c29e804900761c043b587430a7e20d4398873909ee0214092810508623bf414c83c50582136a05fc013005a04a413a83870a6a00ec17181e9022a04ac3d280bf0ed61e4c29f873509ee01a41a282c1100e1be4aa440bf84ea0e1c29e80490a6a0e245118a5323621dcc0ae88f3017e0f8c093853f01da022ca8686d70e221cd48b59636825700b4094827500260e1c0b1870082531854009802d02521dac01d8743025605e43a9879304f20e1c29e853f09f219649de4179906a077c0ed812518360fdc6b0414584f20e1a095c01302521d0c3b5803b005a051409587a50ea61e4c13c83870a7e07a439a84f709f601a41d083450066063437085c50a32552495084b4825704a40098163026a004c0948163025600b49f5870482c705140098743007604940f48c0f1df9051600987430ed600ec01682e304f21e4c3a988348253185429440e3887e589a03eceed033a3f3a01dc02d002601f403f80bf0712014c52a93490dc6038c30a803a81c71dac03f81db03be14d429e853f020a1e4c398873509ee13e40768299279a196426481410fce0be201dc01300fa00b403f80bf07121dac029934901c604a489884b10f5205142bf85f909161dd428d816302824d44403872f0075058e72c907d21060a4c84084bf01ae1312094c07f017e0e240298129028b4d2452a876b0ea64b646298ef482530e24092812b27d6233c38240bf826a1dcc0ae88f302c501f6071802d002602fc1c4876b0c2a01f463e82e304f21e4c3a983c5107d01f6016801301c602fc094835b0dc601f46ca82bf069101f61c4835b0dc601f43b5935500a61294926875309ba1e4c3e7812b27d504a6009802d01c602fc1c4876b0eea4d54029851b03ce078c1718045025609e4135827504e21a5c3c987230ea64934094857f0a7617e46c481451a720efc23083e11d6e07d40d08401060e3f8c7148ead029e123205fc1350ee60bf469a81e30a7a14fc59a804318fa0d6c39886e3017d058e0768104824b1dac3ef40e3a7fa00b2034d1d71df900ee7f687050bc61b543c38aa1095500dead29134805b004c034815d005a00dc071812507ea03b42f283bb0ee604d416d84b307c61b4c3da8725124647d43b882ef0076366c3858060824b004c034815d01c60eec3b98135016e3ca40f140e3806e004c016806901c604d437096a523163d0c18a938922e23d442ad853c81c700b403480370026038c3b980b7011205742f28773026a058c09281df0965049637086150ab605742f280ed02be04d405a87030e0a196c7e440e3802600dc0348773016e04d40f281e3040e065c0b180430c2a156c2d5892880d3004c016803705b601a4b5286d3231609dc62793890c2a156c50f8a8912f2308c29b844107ce1a5440390fc80d300b401b8069011316fc30940738c025482034c0370026) (q (ReplayFast.packedGroup 6 0x10e44fe40bda1c227041b68a28811b062c3b687ab0e0a178c2ac866b0d261e2c3c8867d011a35c41f581e9064e0dbc2078e8522fa007c0668a7505d502363828791011a0f74774408da7361d02041c1c5063a0b7a029c0ed0c2a159c2b2855d0f56020c4bc85ab00a62e1c40786a714660524043c447289a11ba029c6150ace159404185ab12f203b42ae87ab00a6023405e839720be021c09d83b2817b1eac2e586d50aba159c2b282ff298602f48d3842b22ca513c25a842d02ab519416e40bd83161a4c37c878b0f0a301408d80bd0b1614d40c340bd91b2379c03a408d80a618542ae82c70ace159404185ab12f2442407685bd2272466494790f902ca023405e81550e5a1cd43d58d06859b44fc48b417787e651ba0aac7ab078a233c0aa879514ca27c43aa834e817b1a1c3c587850179014e30a855d0ace159404185ab12f203b42a3818b0f56164c1f683f50292271c0bb80530eb608f65278a3914be291c21b823c80a71eac08d80530eaa1e3c1e291cf01422842029c37900a61e520bbc78b059a0ea41d581770a0610440fa41499a0e0522166c7851d3e19140f1408381da18542b387ab0e0a1fcc2ac878b0f221e1404182cd23b6203c1d982fd20290b3638287850aba1e2c3c885590bc60b1c05e82cd05fe0df20acd2eb0d2d02f62de919926f6160c0c182fd08264f3487240838c2a159c38291a90bc605648ed8083124a02f41f641598c2a1c143c8855d0f5605642e596472bf20b361fa826b938e0df20acc6150ace062c38287850aba1e2c32287910cd6156407687ab0b7a07a48b4815907ea0bba0acc7050cd605620f4c3a90b06140a0acc7ab24fa0bac24c83fd080253fa076c6150ace15942ae87ab0b2603b45c391db101e1a9c223846f2a3a0fd41e440ed8c2a159c2b2855d03161eac2c980ed0b7a1b540ab83e704d60ef42d581e902b21e24166839720be039c85c95ce859b0f9c741904707fe3eda0acc3e70ace15740c5811b059a1e3c0ac905f03123a0c19a870c859b159c08d87ab221215743ca8755239e2f5416683f50e0d0b361f3928f031243e47418155062e273c53841e987ce1eac34386930df21e2c3c28e9f17aa3014315864502360e1c0f48c9f13d909ae36a87050fe61e448d48a8501460efc16640ed8c2a157416385670aca062c3ba87ab0b26172c2188761077a25e488485ab29c219cc6cd839b0e3a1cac3c48591278a3b8c06f905f1e4e180c87c8e832702549406880ed04d50e6ea7087ab0606172c1cd878f02b227bc82f83870c063a0c534952521c10e6ea7087ab0b261e5476786250e7a1d542c88bd502ca3b8c3d6905f120243e474190e9070e43841cd46738f5619ac343878b0f0a3a7c322838703d23a0c33947618c2a1eac38287911f7d1d063d58a848863062c1f483e70de24e6c4bc87050fe646a4218957c8ce729ac54b87410ce62a2a3a0cb27152e19cc4fc8a9911ba29b239fcffb230600a239dd0952112142c776473589620eba398c14b28091cbe9cd83ea843f1a1c16e8d731fda1e6410f876d26aa0492394d16528fa49e238bc16903de1c5a393c31f02220e5238bd4f5115e201485887168e370ee4a4a86e1051e4c34621872100ce09bc6734717a9ba2b12388c20d2c1905f60b4817c811b16148b2808c8a3f155c46c85230a3e1fc46d84603aa3a11ba1a5cc07161e1e04951890121d21ef41a543c99432289c1e4870c8483180c120470d948e290c50c95af144d1c1e50c8a1112de289a301cab9152e108455244679382119c89742278c063f5a0c6c227031901ee113807a83eb089c0fa4073844e01ca325c2270c95036611380d882b3089c0ac46fb844e2e12371c22719351b7e113878686cf089c1b3421b844e086a366c22713c51b0e113880c8567089c15942c3844e0b0a293c2270a4d1ace1138acc8d57089c51f46a3844e2d4a350c2272cb11a66113889e8d2f089c7e1468b844e39da33ec2272179199611394e88cb3089c6174653844e57b2322c22726cd0ad611382b48c57089caa44623844e48ca307c2271241182e1138e9c8c03089c38d435f844e0d7a2fac22713d117a611392bc8bcb089ca1c45db844e43622ddc22723cd0d5611383548b6f089c8b545b1844e57da2cdc2272cb5162e11394448b03089c9a94577844e44522b6c227290d158e11391868ac3089c8ad454f844e510a2a5c22719c114d6113934c86a7089c1a94531844e4d92295c22725ad14a611393628a3b089c9b44519844e4e72254c2270951140e113936a89f3089c61c44ef844e36ca07cc22701f113b611386c289bf089c39d44dd8d9a1b2c56744db93fe4aac508410582660412268c40d16d5133e2ee81692ba24acc5dc44c982d229e2259c87909c512c635886b90df912561e08d6e891f074c7884241952e2afc5558aa514f21b2c120448d8f7a2afa237c021004e121461a446783a606aa1a4c34913810c1e183926688c31204aa5444d8f9a54ea21fd4af06b602ac0568a75003a019409c4439954a2a6c55f8a97151e29bc3a4884d0872186ca3b8aba88772f7c2ee8bec88731b2c5528a6715722a6c9358099084211bc5104431844e0d6c03d80ab0e0a4d0417d442b8d7257e41d9440982d2497a08fc11f1aee3c6c24b8f1687eb179c00643f1948e177452743d7a1f2089c073900e83af) (ReplayFast.packedGroup 6 0x15743c583270b7a046c3558b7302ee0bfc46c42dfa3d6007a163c01f286649c40f583f51f8e47ac0bbd49f008e01143b6801f0d0e19ac4b8943306de0c6c0bb408d8c2a0234a4f8047002e006c02180450eda007c343866b12e250cc0c585470aba486c98894d9243e0dbc85783c706360c9c5b99551132a05dc1fa8887164e0b1c2c9967914ea224c17f894f12ae25443428952858f1b54a6f8d950bd2591a0bbc93d125a24ec49b892b124e1d1c0bb408d803e1a4c17086150f16157407496470eda1a1c90d808d29be2a8429580332029023600f94330d260b8430a855d00ca03a4b2386f112e216f4000808d07ea298a15ec00f12890a6e02280471ce908260748208803f1c146cd801f085e1b5425586170ace159414d80590036536479f82dc85371c1400f86170ace15942d58d9b085e1b5425580e9171a09bca2d8267885a00849e8423196462ccc6238b2a803f007c30a40bd8796289a00fc5650ace15742a385bd0daa1bf437887052d3a25c4a1985e7053608c407482bd14c6003417f82670b56438ca2789df221a02f400f801d085653443b6832700c1099e4dc895912da269c13389da857b15742b285670bce000402c8045128a00346898a751a590a6eb4e855d0aca16f436a86fd0de21c14a1985e7096a0a6c000805900360154a93842d06320b7415d829112890a6e2b3811b2d3a15742de94330bce298c00682ff0aca159c382829111b2344c6834291801a0bfc897426b8a6244b2133c4b7016610dc87c8e73058e39b207cc0f92421091e791867c848b0ee4869871a8483241c444890910da138427585b50d961d2421092b922322804a1e95610a1e097c22e870e83f71dac2dd41e98eda1e744978fed081654920e2d2270b86591c3ab84ad29be1c1437693e908d2008434a80672219068636987a5244e434c2e196470eae17a425641778c361d8c517890e82bf32f40af83f307ee3e520afccbd26890526523875f14c1050e148895e826f347c09b8e0903623a6a09bc1bf036a37e208fc083249e0c5a068c5df176503165028a2708122dd2029c0530c2901a62358d9b1fb5014e0008c270f56000408f80c500a604dc0e28fa319ca01a48b4924914c901a67d193110b7a1ea47bf85e7078a1b5c2b1828f019644ec53a946f01be161421383a101a219040d093cf06d2009c22b877b04ce54940a181f51d6e01a42d781ef02ee09946988c2a826f4e6cb3940538002014c61340ef8e0a486c1be4053818a1ea43d585cb13aa0bfc08f832700023dfc7d18053019603bc09b828f076a3234532413786321c143f9921b076a05249e28a55225d03be3d485cb13aa3e8c0658f7f078a44ec077815b14ea51f41d081a081df15bc07782bf026d014e3d487ab0b96275417f8fa30de20f749798d43234e3234029921b02ee06da062c001184e000408f815f0b7a07a49888fa303f60fac0628c2d084e270467241fb8002047c0af85bd038a180c9888f7f1f461eac9cd8387227607ec2c28085244a45f488b8fb908ad07ee3d5849519c907a63d583be82bf3dfc7d187ab0b96062461380c50de24e6cb2391a7078211ac2b7815b070e4c6c0af40c587d6020c18b80c529a1014e6149249244a091402941c582b64b8c09c856f004600742358d9b1869047e00087ab187e1854000931119ca000430a81e9251e151c7d181c50b7a3dfc9f981fb084e161408f9249299651ba08fc5b10da2583c61e87bd03de2f7408f8b6283f7466409e8a75032e0fb417483fd093107a62a381c50b7a1eac2c9834b196d07162c987ab196e1ef45f58bdd0a5a2d8a077c61d0ade12d423591a6818703bc0618efe81db0ce478a8e7d037e067470a835b1afd035e8a6868480a7115c74040018c2a159c000867f01ae15743308c090e0a19542b28a1f0d52352c01286ed234e1b5c02984510f56172c1e2915f027203b206bc0011096198433f87690c2a15742b2856718121c1436b847912f2412412386a91e01014e000884b0dda19fc8d384510cc21eac30a85cb0aba302438286d7209228cc6a5860307ea3282000c7ab0bce18542ae85650ace014c00081ad07ea07142d580d702760b1c0f4848b0b7a271c08d81fb05364f443d58d071cb6377c83f887b20f107ee1de8e5b20fe3f0483c8ee1089e12ec0a5881283d318542b281c50ace157400087ab07ea07a206bc76d01ce27bc82480d703c2367473241e98b5632843ce82dd1e3254920e2c7ab0c2a157400083f500a6159c38285e30f2246a449281490ec2457c2e541498b7a09aa09dc6ef207d035e3b680e713de41246ce80878e4a0daa000c0530eda18542b385650aba1dd4000818b0f56046c04385cb09161b544ea8157058e0bfc04685ab21f202f419380d708a224bc35c92eb1a0e0ed206bc7ab0b5602f47538d07239e52548008e5b20fe3b847e0907901ae052c0fd825104a6092480c40bd87d606241e083171ee23b847e0819113f902360c5876d0e0a1fcc2ac86930f161e448d4867d1ae20fac193851925d62a841da82bd0789021e30a85670316014c3b6811b0aca15742c985bd011a25e405e8327010e04ec3ce9269125d04ee3d585ab12f243e41e2916925c603b6532824113f9021e3538087146502f62b385650b5653844bc855d0f560fac30183c12a4a115c35390f901da02f483740ed985a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c4e9803500ae015400b80150086016402d81851a2634b423d81f10bb218048c48974808f00d44a2805700aa012400b80150086016402d8047293e1b544d582bd030a344c69694810b7a11ec4df96010c0228544ba856101661bb44f0843703de38ca023c2bd128a00d402b8055008e005c00a804300b2016c0c28d131a5a28cc4d58063085a30cc19389e112ea02cc05383a101db07bc71740a79a5e1dcc21c89be80c7010c4a280351a2628cc4d5805700b2015402d8d2d002e00540c28ef1014e01144c480632a4e0d241d3830112ea0f6c059807d01da04760dd8e3080c7015c02c805500b634b401a8017002a0614021804500bb0e845324035808601140f18196803327ac00b8019002a0af40c281968037015c024804500b626ec2b8853c80332514007805700aa016402d811d006a344c00c8a0f142a17041dc80628033251401a8d13023a015c00b81170f4a006400d8043008a016402d91b7044a10c402e819f0b0a160c2e08429069258341d283a70e0a1c2c34a86df02bd0176021804705ee015c00b8945022e252c4a3895112920444182805c806b047402b8017128a045c02a80150a0244342188034823b010c022811d236a0e84148419780860114148411d80ae005c08b86d3008e010c0228059071e0474619832706de1c740cb83a10f69065e02a894500b2073c0cb930d1321073e02b805500b2016c50a8343032b0ee41da411d80b2015c1c78017128a045c02a86d30f4a010c02295f9064629d40e78197023a065450784a50d310c8e36987a5128a015400a8d1307560e842bb84ed014e161419143e78d8e0f9a21cc04900864512218c05500b22294180831885ab164c16a4301808e010c3788300885f274c28d80570092010c02d856b1a2226da205c40b2079051e26c8146885b012402386ed28d10d661ac83e8885717448d14427a196060c0c084810f4e1bbc36884ed05321cfa208c10126720612207c5df17d906bea7f8f03037606bc7b542358ede1bcc8bb92d30cd209b423582350abe01c426984cd01ce178a11ac2352d3e056c9698f8128cd08d696982350cfe519a11ac5330e461bcc11a8de3099a4abc35791f70e01102e72484bb20850dee1bd8377168910060df8e00831b1b5c3d3818d0dc50ffe1a9879687fb1b447f843e789d611c492a435d890228cc37785e5118105e655a8a6714f22ae410b89fd0b5a43fc0888a9702f22aec1f38abd0ce2170460c8ab1296a2a6c174835d1d5e3e242a393fd26fa1e621f3c74f0aa6346caae871923f505e653c89fd14ce2ae487f8a97156a16b424186ed157a154ca5a8a9b06ba2ac42e081790aee081475c43c98dda06821ded0f50c4614fa1cdc08514c90e1e23e94b4870b192c350436d9e7606bc7e0413794ea43d409b426b84d614e4947436b8ea61dac155800909ee14ec47e830726a90d3e3b691b50da61a1c7f68643238a00241c2856a86971b2c6b54339945a286c0b689f4866b27f452785df14710cce67c800918b10c9642b8a348183148c2f580c0863b135ca02431b8ed61e5c85b942c85f71b5c0c642ef9f56368424b8fae85d335144b242e18be617bc83142df864a2c5a163c28f2b75090636985b083ef16d495141e9848207a40fb81eb003e2c745978a790bba33d2120c1e90447003c50841e983ee007c12082c70f3a07a402d944883d307dc12082c703161db43ad801f0f3a48643308b87001e167c0f581e91a8e151c11e41e9858e1a1c11191f105c1062e36882dd0d0e1e743aa801f03163fb47f8952503d2350400d8b8d23e24982163c00f003e28dc007859f0e921e7c0f58cf52546242448384e114ba2224275861908424ae4500850f06660134523424183ee167c0f5801f04822e4c54b82c705be1e743438b8724322e0c3308c471742137421b93ef0fde2bd216fcb930b3e2e7c75f89012326133c51b424183ee167c0f5824119ea4a8c17f8909120e24045c384e11112464c16f92b90666280216fcbd910862ae2120c1f722ba167c0f585e70eea33d495182ff120e2e1c16f85dd137a09045ec42df91121d243cf8ab915561864210804d24fd0b1e5c985dd152d07de3a4879f03d6007c0c58bd32bd25afc5cc8b330d961eb4484890709c222240fb8be9252e54bc5ac831b03d22f9c2108517257107de5cc86cb16661bb42288be708422e6c52741779782134455240a387da57e417d40738d962c9c3d6401f83d601cc0bb801f0d221a4ca1983f50c2a159c3c2878b0f2225145c689fb014607da161d39b140d01ce00f80730f0a1852074c6d508ee1bbc8e8854b05864f42039c0730c29039637c82c280e705dc00f86870daa062c2b3879100e611ec84b85bd154234042c7850301d2410480a407382ee007c348856700e61e2c0c5826b0aba03944fd91d105fe03ba072c177003e1a4c348856701ca344c148ca7512b905de30a801f0d0e12b42de8971286615743c2878b26221df40bb85e707ea0a4417f815911b105dea19808d94c625140004073803e1a1ca19808d02ee01cc0f583f5095a0004531407382ee02343b6801f0d221a4c34389710daa50cc0c582e10c2a01942ae878b0f224c4403984ad0cfa16f4000815705fe231c531829b91b24a148974177a93e015c023801b008a02343b6801f0d0e1b54a1982c705be0a6c1b784ad27d2) (ReplayFast.packedGroup 6 0x42c03b809d021e1f8c19e8c8b104220f441b816f09c243a440a863526e610643e387dd069a0b4c11b4171863e085c36484eb0cd61d3c414882b10ce20ec48c89090c6a0cf419b875b0a1a0dd43bc92ab174647145d2410b898e0a0418f82170d9213ac3a787d90f961f8c40f825f021609fc1568829104a219c41d891921d20cdc1cc937302e20d1c3e982370c6a080420c87c4846f193c11b427f898e01dc04e425f85020c7c10b86c90e9e322c4b081710139025e275867508be11643378ba3092a2e842cf8483174901de03b847506f501463148235000e05cc02582a10bce09fc87f80971286014204bc26304ca3104513405198ce230c4468a0102161d3c0a786c708e21674210886f093e13ac10b820f08be22cc04b8dad00ee00ac45e850521fe18649ac80510ff2220c12f84e284ff08d40258629000e09fc4ff42a18e9e0a84363821704ba148c5bb42a189ba2b5c570846b0be21492141c59d08421b1c238874f0f5a0d2c484890709c221b444492b9094650f40a7821500ee117406e921c846b012c3a78235148628dc4ff821718ce36b44628165105e2104a47933b140e4bcc50c4235801e05cc335804b0ae608d42d2827f15ae01245528099179e05a40f7926e84ff169400790ff0e2e299a11ac74f171e2b3c54b84eb0b42044410b94dd0ffe222441d8513067e151c1ba83810f322e8a0b6c5df02da2e9c2be84e7046a4e820b9c04b0e9e05cc5c786c704fe2f3c2d187ad1202464c521800f154a140415394aa84ff05cc5c7804b0ae60124521800f154a2dac0b585a5063e1b1c4d889b50e9e13440f783cd117a1ff41ca86310c66069c0868109083a105c10882150126419a0b9c04b0ae605cc13f8a370b42003c54b8283174a537440087fd081a13845b392d10e362b3a141c57303d230f213fc17300962e7451b800f022208b454b4219a6f24aaa0b9c4eb00961d3c30c87a108e210842ce86c7050626a488c8c7b182e22f4461845b0bd6464c44694f51402053c9638077021609fc4e8821911421fec3f085dd0a4255cc0b9427f8b3a13acab78c7a84bf464ca7a84710f42097a10cc0dd0056218c3f284e3013612f425c88d7080a09fc3e4404b963a2cac0259119117a464c10c425f968612f40b9828111ad012e58e852b1656012c4558219a9ea28440ffc00f0991012e3358629165646f4363859d084211c44be898109c221b495c849f2ac2097c06e845d009601e415081ff1032206c3ea87e3029e026c442800f23265a3c53c404b96561084363886d2ac211c42ce849f01ba08642f38629237a25f44c0861900961b9425e8c2b0fda2d1c92e814f89d616742108a01029e143a10cc5e70d8e2cac2ce842108e225f44c088bb135248c428288ab1152097c22f886d1112127cab08a0101ba053c3ea80511032234c0ff8c2b219e366433b41ff83fe0a8410c452b965614ac58e8b3b0c5246f42ce92310be20f9a295cb3b0bda2cec59585251639148e140831f0842319c6488cd3117a0fbcaab437b89d60a0418f8c8b0732214c42a84e10fa2430c286857c84730dec50b837b07022822024cbc11486003c55281ef02d208e48da82a71eaa4a14a3e807507a60f4457d8b510482012435142a78ba617745e381eb177108e65218bc1001e2a940b481ef16561b4c3d285230ba6177c2ee8bc7174e2ee412296a504721bbc8c589d515ae0c0c2c9866b25ee2e3c85880991002138441592d1054e1c445e445239486003c55281ef1f822f34521800f154a05a40f78b2b07722b5c91d8b8f0a46489c0d083c90eae1bc45e58bc915f619b460a4523977e2f3228bc0b31c91140e0078a42885f10bc847450182d249ca26ec5970b3a2f1a13bc6d30df61c0a11cc6d32d4a462c13b868d0c1a08d45054059830601620b1c2d902c60754422421d84720872009ca9b15622a9453c8013151d135687a9311023604642a0806d2485133e1c88c2d2c0d12ee1c882e9031228147aa44b587d64b7a255c33b211d129638e942283333f4c8d9819889330c7c50944958e9a56242874479808e5a22237c46f178e2fbc6d68b9c88df174c5528a971b5a2ae2235c5250bda0f9a220c85b113910e65ac80f717d510c671b85eb1c7510be0078da8885b000430944278456331a208c4f70bc6164211ac44104690e3ea688c8d09fe4cfa1bcc28f077237dc2804015802a109a1b7c0150821063600a818c86d700541b54143802a050a1a8c0150e7d055e00a8156868700543014001802a0002029c01500a50c1e00a8306864700542374301802a0d4217bc015171505d600a8174857b00544bc42b1802a16aa148c0151a0d093600a82b083f300541bc41cf802a46a20cfc0150bb5065e00a9198831f00541264147802a45b2053c0150b6d01c600a916880c7005488b405b802a441202cc01521c9015e00a90e280ab00548594049802a4262023c0151ff5011600a8fd48087005461a4029802a00a201ac01500e1006e36e8efd0742067a00cc6ef0902135200ac04713a6251402b805900aa016c15e8d2d03e200d46898015134600642d98049008601147a08585031e051c4d54015808e274c01a894500ae0154021804500b2016ca4f89ab002a006c62e89c90ba2201c0fc8fc08037527c4d5804713a6006c4df85d5085d005e7f2881d1df10056a4f89ab128a)) (q (ReplayFast.packedGroup 6 0x13e0258a6100162efc5088a61070218a495f81a1079227fc0e286f11d6a085c8e7951323621be47fe404b801618a4025804f003e01cc03bc5c3034212b40e2945d04ce537a039c6290016012c02794b5003e003c2b983c5292a08ac36d8a9f00a23a8c0f7848c80a3003c00381110a8629e41b08b22809f012c00586290ae6013c2e38a5900a1013e025800b0c5252d400780070c5205e40b485a10c3215cc17492bb115e2014027848300e6537459d407382d2168495d88af100a22ac00787a10ae607c41168f55034e0444a3e8b23158a2d0411584730dce0a947c4404f82d215cc00782e9147607c47aa89cb04863aba025c0070b42003c3d4800b0c5215cc147854f009e0c3c18a804b05d201441dc93b106f25254905912f210628ec8b2807f045201ec014836f0dda03ecb0988ad1a420fb4920803b0ad10146007857305d2001c2d0807280971ea4005828f0a9e001c2d0800f0c5246f42b9824500961b143d68901232601440ff8a7929fa2c8a028c6c50b421eb4483888909d60444ab785128097003c5a38abf176a05a4025404f8016003c314857300a2007c0278705017209cc16294950451013e007857300a2091400587a9051e153c36a82cb0016003c00f804f187e03442ef8938809f18a4005801f0eb21b6cb238705009e1bb4253861522360df2028c7a900160a3c2a780070b42003c2b982e900a24584039c5c718323f9a028c00f0f52002c147854f0ae60ba431480510452008ca4a94c302320b1414d4051801e1ea4005828f0a9e15cc1748b2904e201441dc83fa80a3003c2b982e90b8e013e00385a10ae63bec8ee85430d8a08c2026c4eb0f42295c50c8a5f27565822025c5731d62298ca8f800f115e01cc55f401187061f4c140831f09d618643d083090616012c6698011083e106441e8837021620ac8748815021e013c660839904be01dc0b787e31042025c3e3404b86160c241c186c907de0dfc9b9810b10a6107ca134007801618a4025800716d601345218bcf001e2a943d2857303de01442e18cfb05662bec0ec8ba680a3275425d404d9486012c59586c50ae6003c2d392a502ee2402025c04d1656002c025857300922f3c5218ad70d8a169c95281690432240433591930af65a745d3404b8ae601245e786c50f522cac005828f1486003c2d392a5154a24040b491930af6153c5d3400b8096002c026c5031549002e0258b8f0ae6002c5b58049179e4c14480919302e619ac4218bb9009a177c5d392d3179619b41538bcc809b1404521404b809a167421084eb0016012c2b98051144e003c96380c52abe2212028c04d0b3a1084238805100960a3c04988ab11521f44444890b00f24c1404a8a6281270144147804d0b3a11c4275829f02e6012c45d94f502ca024c04d800f2972250c49f8a19050603dc53193b114c1026e14784210d8e27f49638b9b11162afc04ac3b90dc24752049c66b0c5215cc0d6816922220cd41f892d303d63ad2026c4eb001601440258b670f520a3c0268a37001e2a5c0b480932b4e15f45c1846d0d65024e4578073900a5372026c5a1146d002e0b9804b00e618bc026888500162e3c51b807989d61684963400b809a2214434817300e618bc0258215042218b4017831f00a20a7c3a78471001613ac2ce9561258e053c287849f01ba117c4a187d511fe2cdc04d80792a85002e23889b51486003c2d2816b25e20254552849f0126117499888550fa25a8c8e1857b09e613d4005888309c50136026804b02120272026c04b02e60c7c039802f0c5a0854317809d232622ecaa7874f0c321e842758815013e167427584710e9e18643d0894314c607dc484890710da222424f9561029e143c22e85eb01ba1ddc026941a813f012c18f874f0c321e84275881502e60144039809d2326553c45d859d08e218b433585730dc2027c46b864d14be043452392d31d1228e431084bd14c21ddc1f3410d8c9a297c28d8c090291027e0258073013a464c18f874f0c321e8427588152a9e09ec1428a0700a21b842ce84eb02e618bc025862d041a1d3c04f850f111621b4ab08091061e0b2a04fc75b0cd6151c3bb92e914c102768749193171e28dc38a86a5021901ce03986a5013a464c04f8b8f146e043627585a12bb9027e04e80730d4a1a74025831f00a20a7c0b9874f0212464c30c87a109d610842ce825d1b5a4ae445985052a9e205424a88c30a421ddc437888d093e053c06e8441013d04261c885731486003c2d28176813b01cc14382890d3a012c18f81730e9e22f43fe883702e218d48e692b9083a105c52189b5001e16940b58aa5067a0cdc086810904ca1f140f687ca80e7012c18f81730e9e18a404e84eb09e22e3c5dc8471040220dc480807314862f3c00785a502d61c54552833710aa0dd43e8927308de0b6c0b695f484030274275804b21d21c54521409d80960c7c3a786190f42080404e88148403012c45e81712572080452140738b4601ca100d6a310ae1c520b8c837063e2e3c9068a36813b012c8748715146e012c8748715232605cc30c87a108e21b1c46b8a430842167412e92b911661414abc820f1186117c290886f093e037425e84b2812f08dc3ee405182e6012c3a786290c321e8411a800709d601444d0899d159e2d9c3648217063e0a04263809702e23f446e482ad04c6) (q (ReplayFast.packedGroup 6 0x32da00ac1eb09ee005411885910d5e450c99f86150ab6157c0488c3f02ae047a048c4f7002a08c499f8090802b13dc3d38015012a47bc99f848107d20fb44ad81470302060c37b837308c2182c1a882f30416185406c863f0eb1025600a809187da18542ad855f057a0fa40a395f92902184c9cd87030e0a10442df94af0da20a4c4ad81830eb2028c06392b100ce049a00ac0150c2a4fcc13c855f071a1c1200ac6130b7e30fc30a86130b7e520404193c5002a02441978095196e06740de81b91b0a0d6c70d409587e63ed2048c1d303820fcc788401581064f142df855f0ab652043d380950122037c65b807d1b82125c11b8f151f8a0744b0784291c621b44010834302ae00540664237837616e211acf331f5206ec82e423198c2185210dc21b0c0a17cc739422d8ee616ea115ce41045607540e08e2a845739240de8fa4844f29d40f189fc843b0d5c1f2421b9ce217bc737410d821a0eac2c589c509d90866391875723de014210ac1f115a9023e10d808f008508465bd8bc9167e0f34107c1670e4d01e60f7807884131b4c2ff87b48403281c1e78a1883ff044411641fd852e13b20f6c4e911ea10dc2a4887283cf003c52b41db897e12e472f41d9801e4a140c491b70e5102ce05987bd132e2c2a059cb0d01662ed20e4c70917d9071661684cf151d0566004878f02b106861b2938c83271b54257417d85d223620bcc58b138a0e120b9c1ad0d621ae40b98147074e0d220b9c29d021904967b8813703223f0208dc43b157d037e61e8ba48017002c5cf408d8b26184a039c61300af07ac02b85bf011a037c039408d80ae0234b5240df85fe003c4e3408d80ae120c36985650ace07ac08d407380ae120c2df86d30aca159c2a3801f03d60234077807301be046e09d8e9f231501ce5278073146d037e02b85bf236a1d4c2b28567003e07ac15894e101be1e1408d88d9001e056206fc01f00ae159c2b282b129c207ac2418449011a583c8da86d302ae16fc3a980010eea179c3f69311001e473c1dd822711b237c41768c8d25d6056469f87c31d4e1a8c3c489132212048406f81e7281902362b3856500ae007c34382dd0ab209bc158812480af023400085650ace007c0f583f50b9605e4158817300ae2afc5ef85e11769015e15e8a3309023a7c073944d00ae3b3c2c84179803e07ac00085470ab21c143358ba5179e2f7c9408bfa82e700045318567003e172c98880010aca151c0f583f502e6538421f85590e0a2aa455b8a95154619ac9404173a25e23642c1817305221c120b9c78b0f0a1a2c1e0417187ee124a082c01d00461dcc082416f80a6184a0b6c76b236a00247f686710ea61b4c3d283870dde171486a848121961454276864b0a6a050c1dd416b8ad217e20a9d37b0e09053e06586ef09dd052646c8a56813f181404f412d89560ba2094c7a706b9030e0fe80c2821f0b6477e410d9de21a82054c0a91ab10166022805882170a3410e410983b61282070cef10be90346042860e810f1c74043402d805a05f40b38b70818302a47b781c91cb102e60608c86815302a405c800f0a5203063d487a7018902e60548c87001e14a2054c00f0dba02a487a931115263df47a98f7b0bde184455a40a9817204a430986dd21ea19e40548d5d1526030205cd3110db902a66c181931e39025e04b8208813f054c0708555025a131204ec78f06be09aa04dd347075d025e13780a9056e1bc42544095812a025c0dd81bf1afe14a470a4097836e14a46f440959f9e3c546d281d10a5238c2049cb5b07b62c1203cd2ed1569001e0038bc880e729749188a4280a329740088a4e809b0c3c145962680970c3c14583e32c4e44ccb55401394f2085c53340118ae6012c008800f0312102400385a10016004c1df807318fe1b6c4ea80511d1d004e2b9804b0022003c0c48409000e1684005804d0b86068437786f100260fac6168f74809b15cc005804b0022003c20487a50ae6062460c804d1ea901ce2e38442809b27541744011800e002c008801f14ae1654026804b00e6240403c8ebf14c501e600f8a570b2a289c50891b5077611f498a8a39140e0c948dc40738096289c50880070016004400f8a570b2a13ac3148573232643a4206842b146a27f451c8a071ba201e45b085c6802301340258a271422001c2758629237a002c30c8a61002227fc0398bbf07924e6c52f8a0700f71d741e5837080e7289c5088a6314c20c7c362869b188e1d740a48a39255e297a008ca61128624fc24582170d920044aad404d8096289c508831f000e13ac31491bd00161e842b9804d13fe52d451c8e8908e6007c1bd8a610aea01cc30f8a6280e7085c30c8cc304323acc3bc8814809b012c5138a11063e002c36a800709d618a48de8573009a261c9eb91ad00f201cc67d8c0c80e7261c21984770ae6538c503807324da10bc69d8cb680e7297c374807280f3007c23e85c680e7297c5308eb52a5a2324abd404d944e15cc744801f14c228e418f86190f4233ec5038a3510a6214462592cb0d8a297c1e48a62809701cc025804d196d01ce025804d14c6002c00f804f8f7e295a026c04b142218a400391bd001615cc027801f276227fc10b804d247230647c491cf27660df2026c48314be007c52b91b50ae6228c51c8e89009a5824351876d07be05744548425148d) (ReplayFast.packedGroup 6 0x2b404741438d064cfc988800701be0ccc06e80d90f4a432c3d7872b048e17040528083032e27f40698a49031a02b2021c15b008504ee09d83ed0c160fa209dc519022f045c1dd41278dde13b2047c481011d045eb4483ea81e31bbc1c240dfa36a037600380a50e3e28ea06cc223014b120436987a50dde13b406c80071832029406e82410ac60a640a3805500b2272c32583ad09fa46d43d284ed21fa1ed43eb82050e3a14542098e17087a0e2494881a881bb120436987a50dde13b406c834301ba58ac2c980df0ea646d43b683bb005e050a06fc4810da61e9437784ed04f60364003804101be2fca071c56d07d5037e5308abd16fe45cc24c40dd81b2001c1f48c1901ba46d40648fb681bb1204369962b01b20fa41a187a50dde13b41dd82b50cb20ae40c682fb01c6057c2c1836f0dbe0e2206cc00f01b2281c0038a570da6302c521816d0906297c1718751144e1e8c18f8a350c8e291a06cc007001e295c24096891aea0eec8da8c0a81a729e41e68b1a819301040648abc819f34dc0ed8e610986422a064c3cd16fd031e2ea88e4812b025431340c3a36a1b4c3a9876b00120aac0a287928113001c618407780922daa020c007177d00ce0f88fc08027004c55c400b800e0c845f140078066010400585730022001c02885a1001e2ae40f78210801702240198573008200440038051167e003c1228ab902d253743fe8077232653d400540bb863e323a044c11f0ce100ce044803300e601045e080770176293a039c0730c2902ee5f38b33173243fc56f4043a51e1db433e4033a7361b6c0448bc100660914527804302222cca021c189018a010a05ac0c707d102569d9937d1d9d01ee499824080970a14161403380821e9404a962d046616fc48282af077600cc8a1800f044601ec35d86e10432059451b8a5d063e58ac51c86c70c3211b435b89150cca012c50386eb235d02560078a4e80f7003c513405f844211e2020d0fd0d1a010403d800f013202d4088805f07220ee405d868d0b7e170c5d18beb157a2b0404a40bb8d1a170c02b821e816b047c5e64099823e2d1203dc11f14c1017e3ab868d0b7e1b6c2e190fd0db2003c0ec8111018a0824021c3eb038a3a42020c04126461a3436d85bf0b861d5c36c94770086082402f8bc116662dd452788fb1601017e02f800f0446290c5138a5f140e13ac30d807a80bf164c0c480c507d6017c5218b8f165605dc5e58b6b15f62a9423887fd099e0c7c0f781a71ee6126c2c3405f80be284437a8b1a80bf1dd41c0805f144e28dca9489fc80bf04447468c550295010e34686db0b7e170c3ab90fd0db201241dc8ac515be27fc02181d9022253c453340418eea1a3436d90fd0b7e170c2c987570db20a7c1dd804928ee010c39480411682284416f8b33163a4bcc3d0847104062bba020c29f0e5203dc3ba838100be1e84020405f88722ac45cc8a4f25e607bc0888b0126165504af740438d1a51dc2df90fd0776012407b85930db2003c50c8a5f02ba1d74523854d047a462c344813b018602ea020c29f0e52010451b8a1914be27f436792f3140e0c1413e83d300be217c45595a308050106088804129e22a5a020c09908e2342c0b48a831576080c1cf403f8f820b9201ec76d06b2091c4768366807306b40f98391079a46d401c82e707d500e60c480c51e9500ae55f840f1769008608f80210b8632da010c11f0fe6178c010870b196d008601f8a390082172c36987030de2281c015802113fa0cd428b4021807e047c51c802b0072037c02085cb0da602d401280210e0a4e2401e920902ba347411c9025042640a201ec039023e4f6c30a402b823e01042e58a370da61c0c37887a5007e28e40158031082a1fcc2f187050bce0d6c0218465024e037c05a80dd0a36009406480cd00ce019406781ad0d2a045c30a960d0c7643f49ed88b51486036461d841b24c2294c01e92d51d52112c078912124563e2c12b82ee808710540219043207636fc4e3833502a240bc0f080d31f3e3cac4a081df1eb505465038201079605745134043892e370c25c8dbc8083047c0ab40398072102a01fc11f046d00be011801d007d00ae08f8237005e047c3f985e30e0a28e40209219206e337c25f8e4301ba010c09390050056095c8118251029744ec30a41278e0a119432e826d28b2049c013865a80871194012802329061114a3b870b0ede1d642e5803f8a6a010a015c11f005e010490c9005007e1c142f187f3147240dc25f8e4301ba00ac37887030da632da06ec46500420214a4184450e160e2c2e5402ba43240dc1ad8dbb01ba00ac51c85e70192033403281ad022e3e6c760814b063a28da020ca39008240dc25c9034808328e401c870502a618f431b8469085219ec3818021004a009c378865b008100e60a88038808328e42f3835b0192033403280cf035a045c73c8a3700823e7c76290092076052c01f8255280a10d452f40418972135c7ce8ec3200e3fcc0a5803f04a65012017c5e30e0a179c821903902a6486431e863708d210a48be903d1fee1c0c0108025004e0104227802f0de2196c80582531472102c06480cd00ca033c0d681171f4a1cc47644237ad4a32da0abc5bf196d047e02b861481bf2b6c38240c78eda0ffa04acae9048a2dfa048cfc51cba06fc8444015802a07ac30985bf001e)))) (q (q (ReplayFast.packedGroup 6 0x2dc949924118423124252803b031245841d592850092238c62182cf0b5a04b437684a91fcd012e003800f1476035c00b87a50712532c7da804b05d20ee493d804907da16b47d985810b89012e1c483e901923ea201ec03d0082003c53080438ed6005c0288007069e0ff201ec1190dc2005c003803d0096010c2e2805f0cce001c00b85c501ae03247a58fcd0332029202fc007002e010c2e2803d0096035c08c83e907d619c451d805f05d23d547f38d89014b0ce426e8a4e80bf1bc4187805f08f2463c085945114163482021c03d0096035c00380170f4a010c1f5858105d2023e0628f54808700f402580d7002e023c1458042811f012c0474019800e005c17481710031023e3d2939b0a9e071400c407b8ea61dac26f404b851e0652021c1c5018a12d201ec6e1002e0624a3e9347030e0ee403f8489059e09bc3904019802e001c1748c191f9d005e003801903ce005a00cc03d002e006451c8a432c5a28dc021804b14321aec8da848314be1d9403d8a4709ee1dac00480c30a7d01ee82b81ec809700f40218a270f460064b168a37148616a451c84d9000e010453091b509060d3c1dd8a5f14ba1b9c363804b0475010e01e80170086286462d8088808700f4521804313fe4ec407b8a60808700f400b86d30d3e281c13e8305007a290c50880f7016229842418a5e807b003c00b402f98b2348200bc08f000e30640178017003200f4021875303f61d0c03d85d914722c8c5d385ad23f204441078ea5073a2da203dc03d00861dac3a981fb09ee001c60c80171f9e01ec08083a927020cc41b1853f00123f0203dc753060e063c1f44043811e1f040038043005e30641c991731d5d010e047802f003217645d987c1011d00f60038c19011e00f4017801900f500f68da8019005e023c0638017000e306405a87530f4a029499e8393007a2364069822700863482069d0c701de348201ec7530f4a127421f813d14ea0ee401e40a58032005c0178007183202d41d080a4818f001c03140b5800e018c7e740a587760abc2c28007183200bc00b80190f4a15b403183eb1f9d023e0038c19005e005c00c87a514761d4c33891b50906023c2c280a500c63f3c1a283a101c502960fd876b00124e8c1d2879308ca5a5a047c00714762f1c33885c1090646d43698a57183200bc00c836b0726018c46c8eaf1eaa10fc088816707722c6203dc56919b207747f2406399b21cca017c007156a023c8da802f0772001c60c89fd156a006453c8a6700822af43388aa50b2617040888a9726162264592402f800e30644fe8ab5002e00643d28a8f0f462a6c05f875309062a9455d8a79063e1d4408880c7155613dc004876b09aa02d47524017878e005c369802f00e24f3402285b100c627f41e98a0680c7005c0178071078e4f34a1580632c3252bc9c6923d00321b4c02285b1246a46d40b980be80c7005c1e3802f247a01c49e686d3008a16c400391b5147650ac1c48de702f6338c203402f802e46d40644017802e02b4369802f000e018c51d8017078e065c1dc864b0b620e240af945d2a2615c46904063802e00bc1e38019000e1abc36086b7090a018c38e87230e4a1d5c3d783891476488c0568181077201642fc815f01a644b48e785450416516437e40638d5e0f1c03180a5032d018e0568017805e0f1c00c87a5002e1c8c395807b01b2018c0e240d9878e00bc00b807b09ee0a8c27e84ff0f4a03642c687b1038a08fc37881fd0051036627b8007147615a42c185f880f713dc0038a3b0ad21cac391819705fa17e200bc02f078e0064003807b038a065c1dc83a5017e28ec06b80d90b12272c2e087af295e08b46058cd90ad2005c2a88dae81b3001c03d83c7038a00bc51d80bf0032065c91a83b90f4a1abc35b847b0b0a194c06c826902c6302a06cc585005e034a06bc0071831034e003816a80f700bc03d80c8817f001c55a808f8f822af2017c3c700321e943a9808f038a02b43b68063005e02fc06980ad038a0f1c00c873909ee0a8c682822f01ae0f345b440d7800e0f345b58b7d16ee2db421b87630cae33648a690ee817f001c55a87530f4a0f1c04780ad0eda00640e28063005e2a9405f80d38b1216443d886f102f102fe54d873909ee0a8c6828aab045e2aec2ea854901ae195a031c6c10d6e121c242961700c6325427f84de815b093c57e8fd8811f0f1c3a98197011e1abc052c5850f65023e1e38197011e160c338408f8ea60f1c0cb83a503f6006400385890d161a8c2e0875b0ed2023c1e88b4f16b62d2c5a88b5f16aa17640f6408f84820b3200cc4810d06037c3d8808f00321bbc32540198902036406f8019014a3b7c0e2401981b2023c341951d01ba037c3d884810f4a002405687690f0a115c37780190bca2342056c0df01b21a0c04787af0f6212043d2802f01e10296240868301b2037c3d887af01ba023c2c1813b014a31c40038b3a811f037434180df0f5e001c06c80a50f4a432c99f872b048e023c0568083032e2ad40698c70815b037c06c8481022e1a0c06f933f01ba023ca1793fd178a03643d290cb0f5e1cac12383230f62001c2e080a500aa0ee450880ad017e10fc9ef855711b2147c2f68b2c811f03643d2868301be1ec400384810666050c04783eb00aa049a056c0d9014a29e2047c68301be1ec42e084812d12) (ReplayFast.packedGroup 6 0x38649985b08163005427b8a330252432c3b980850da2011c070401d803a02c40788615003e2a5c36581eb15560c0c04685470ace159455282b1057a1d240fb84e9027a29bc484890704fa20ac44482a90a1e083421082dd157103c638286870cd6007c07841518d6e1b043b985450a7e156c80894530cc5052e0e18dfb123505162fe8fe70c12429a0a1c76d031504f63df813d15c207ac00f8add159e2b5c0fb8907111218542a3927f082a108412c413d8f7a2ba209dc7bf1675047608e8f531c72072c7f3411d9c462a1a08dc0a501de1efc52b8a27023607ac3b6811d148d04d63df80a48237029402780a503162974508808d144e3afc48090e9120e20ec484882b0316007c5188a3d0236281c9cd89fe8267012c2c641319f6e06b47299287036244dc7b6412d80ba29d207bc38901ee4c4403b83d4824f045c91a83b6823b286452180a50e6e0234064411b842e0a049b98e6b07de3f4203dc11b17c6004c03d81e91781046e3df807a8233074408e4117852a49da085d2170215001e00981ad000e177c48f410b80fa43d40db4105857601da080c3e90c020fb2015c1c706da3dc2003c007005503e6003811a81ef001c58a40f1800e0baa077c007196d0036003800c81c7001c90340df800e535206ec00710150366003829081af001c1d840d3800e150a064c0071821031e003857e8187001c89540bf800e0eca05ec007145502ee00384ca8173001c55940b5800e171a059c007167102c60038abe814b001c5314095800e2d92049c0071619023e0038bde8113001c5c04081800e2ed203dc00717d901de00383c480bf001c1e1404b800e1732024c0070b91011e00387588087001c1df40418082010c84385091dc9010e28585071dd501062fd9092807f024c55a403d8736061201dc03b007a07040e68f48807b3edc0da8f6c807741bc7b881b31f8100e600385ca806f4f349c0403391b648d4041402d8fe60204846401d800e30fa00ccef10171005e00380b28027001c0e44011800e1c02005c0070dfe2ad2003c041000e006400780d700161e940088753236a00ec00980170ed600247f68094802f006400780d70076002c0098ca51f26120c55d80170d0e1e7486f8650802f002c90193b3002d004e16e80131f11005e00c800f14f21d4c06b87a51f6a0df41bb8a830eda03e412380612b4234f2008c019001e02fc003c019001e005c003801117e65394003801900222fcc019800b002e0eec1c88b45003a2faa008c0190ce2004401d803902ca05a40038019001e1b4c00b87a50b8a00dc4ea802d07ae0c5a01dc019000e003c00b842f02da0ba201cc0110032002c8da83bb0722003c06b80171eaa0d147e783f31f6a0454757811100ed00468da8019000e003c005801716662cec0b485d3042a0d14a3e802d02aa004201bc019001e035c00380170f4a17145e089d502223abc09b812b05ea09da00ec1ff00ed006600c8a4700860222008c011167d00660038a5718160064003801d04020d3c025401d802e1bc422880508033005c527800714ae173c03a8017149e02240038019003a059452b85cf0ea6001c00589ff140e0c1413e851b0f4a1b4c2418a5f006e28440588a1907be1db460c82471f4a0d541134037a36a002c1dd401d801600644ff800714ae173c00b804114c2007451380c507c628643b38cc110a2215444a87d111be28dc1578593148654ec8778a3908664cdc876401d800e295c28d83e107ba27f460c8a191952284499683771f69006600c800714ae165400e8593002e0abc01f401d802e012200cc4f1000e295c2e7800b0af222bc8e5801913fe23845134019800e295c2e784f10af222bc4048019140e22ac419800b13fe00741ef8a1907b2297c2418c0a803b001c52b801726261f047aa9285236a298200cc3e107ba27f450c81f303ad002e98a801d02ca002c00c8017000e4ec4157842f0312164c111800f148e281c52780bd09e202ec513402d82e201d200ec007003a295c690801d000e002c9d882af0b2600645238547002e120c52f8763047a11f42e2401d8016006400b8007276210bc00780d7011d002e00c8017011200741dc800f01ae062401b800b0c0e003c00b8041005900de00b801d07720224007818901ae001c00c89f7085e3d52005c0170016003c01b85d30b9e01045534037800e15a47f2401d8082006400385690112007400780d71f790076044800f000e28ec00c801712fe00cc2eb85d317a100660038019001e295c605801d0e721cb43928047003a1c9401b803d263d00de00c800f007200ec00e87250dc204c409a8423009600dc324404b802e0142023c53b007b002496c4039800e05b400c8007001e30c200cc01d0e4a4b9c0038019002e48e402089fd01ae00e4525803d144900e600c89fd000e00e406b80172472289c01ec0170312453a01cc00714ae005c01c8a1c8077262c00e4019803a1c9400b801925ce062200cc01d0e4a4b6400e87250e5a1ce402583b9003200ec0238a49015a00f40e2404b8f4a0ef2023c3eb07d200f6b4483290656011a01dc017000e05f200cc3b9000e1ce439286e1002e1e9415f88c105d200641be835307d10076003803d09f600ec00e8c3080771e9403d401d801e035c003803d09f6007401180250dc2005c3d28a3b00961dcc0828133033e)) (q (ReplayFast.packedGroup 6 0x321463b809f0916012405e8018805f00a400580b5018e2a4a014c0290b2213fc27b802f0272000c2c8872b0e4601c403b8f23000100be014859109ee16343d3800b14ea14a4089807100ee055c2b1802f00c60522014c4810052002c0418a75218e178a014c05500060c8c24380290182120423d819725e60d94066832d032e0d941e392f300e243d40058077020a0b1402580c3021e0474a688a5705aa281a060c0c3027d015607f80dc805f01540cb90c70bc604cc2c886c309ee00bc06540bf8d721b0426681168173030407c8e15037e3c52059c1f127cd022e005908f009b02cc0db403580c6002c1158035049223bc045811900f238a405c404387420e9436b8001051e1ea429480bf0d6e010c0a7944d246a019c87996270a4e040a021c30f009a5aac87991328003057406a80010712532c021800b01da000402194cb0712035407a800b01e207340e08f4727361a3a078c0010086532c1c480d501ea1ea429480f100163b347d48dc7036a06747b18c6105c2130207ac00b01ea545472640f583aa070471640f1801643d4076c2350382123a06ac0ef001e0004053d39b07d9010e0008389299603bc007800b0f523ed402181bd0372394479a852921ea0482021c0ef0002532c1c480431f6a029c007800b20ba024c1188e1080873ed400780430015029e1c494cb001e30647da4043835e3dac87a81911da900060ae800107ba029c06a8043074236040058007002e396a021c04301dd004e0098169002e3892021c7a902ba00041ee80a701aa03b4005813701e2005c02140f182ba002c06a80a7000d03b600585290256001c46c40d581aa03ba06dc3c7021e43d409640d58022029c00083dd02ba002c193828f01aa185406d83b501da014c7d180cb01a604da076c4112d36157c06c40db82ba002c00083dd014e005c1d08d8101d903563098010814f0a3c2938011051e1ea42a780390c25024e1d087a90a520552000c09301de057400880a700020b440058017064e049c71881ef0015029e0ae87a927360044193828f076e029c29394c281274e6c5e18092817f0a3c3d486b30ada049a05cc0d50fb221f40f784e51f1d02ce4d98c6e8133509409a4095827602ca041c08303ca002a01ed2871d1600f2045c00b15ee17842ec85df15fe2c1400a8b00808738ec0c88e24807b4eb478940038006010c0a280b902363bc4005809508a6042429480f508cd000e021814501723bc4005803d000614a4532403d81e2010c08d8145017200f489793810016022c0d58a65037602641648f971b46036c389821d034a3e1432f825b07d60fa41688341061a209c6d540998172010c0a2800b011629941649014811703c405c8145007a04249108511011602641f583e906ca5aa204cc11b00860f5405c808b028a062477e8585225e4e04778800b28ca07d40448ed91bc21dfc04c80be824b012c77e40f1828a010c87883ea807b010c0a280b9001643d407a803c817f02fc05940e9837e380c0ce8d548193068c50140c5918248d2060c0f90382075470640b98172030402180b5019102e606080f1028a010c06480b9001602b40f58039000e031407440f1823603c40a290f50227002c0898043038d044e02180b99f82046c0a2800b0172327c0928d190a5102e698886150171032608d81450016066c6ca820721ea14a40a540b98236051400581f1017e02e2060c7a70236051400580c10086327c2948125022606fc06440f18086327a064c11b028a002c0e38b9121ea14a464f40bf96ee051408d813b063e02fc42891cb1076243451d8bc70192483475f820d05ba2fba05fd3310015029e36b88c101e2029c18a80be826b003c503411998e20b5c10d84311c69040ea3e822881c31a7c07040f983a6046200ec2231419002e00e800a81c7328405240df89b6029206bc59918e503060d68392812b030404a8e5b037a41ba060cfb71c5e07547e040bf81f6040c2fb8369094a4dc2056c05301f102560e096508113385c248819d080101ee4e78a10806f01ec000800b079a0f4c1e88037273602b4044805f012902b600583d3006e4e6c1e883cd0f7e2ddc02f8b5a806f2c143df8092800301ec00e83cd07a60f440008153006e02fc0568092817f1ef458580ada736017e03b9424806f2d8c3de8094800301ec00e83f907a60f34046801f0002059402f8143006e024c503897315ea2c1c577827515f500de9cd94af00ee509401b811b16ce2b2c58d842716f5017e1e88c65143202545a5939b0de204f48588805121a3afc2288b5c8003000405680bf18c9000600080d7038900061e683d307a2037c046939b25e6017c08d80010181037e044809325e6025203dc07b02ba003c21680a480f701ec06f8145017f0a549cd80be81bf01ec06f80e301af0c9c06b407b82b60594007815d00f604d452b407b803e01ec0528a370696290a071c0e30f7e395a0aec00f01dd037e06f87bf160a0f3c5ad415b82fe0512047c5e1011d055e1c980b482ab0b243a240238656008c3b9833b03510516007811a8253247c04040f785820512031c0631999038e071808880d306b409486d71466021435386ef0c2a184c029838f00ae01a49ec8fa302c249240aa836f088e3ee407b4155aa3a01dca1280f682a7247404440c58f521e9c77880c518fd03c646086810c29) (q (ReplayFast.packedGroup 6 0x272c018400780e6003c0038012802b003c0058015002e485c02e802a802f058c77e40158012003c005808518fa061c08780fb0075001e309802d002e0f741d0800d001e3bc430a93c5000e360400a8038800f0034007800b14ca03ec90b935f225e134c0034017801a00b4193800f0012005c07d80770135005e30a800d001e002c0158085030e005c066924900463e8a00bc00900be00b2004c00f006a00cc0078031006a005c0049489001a024c08f800b01b6485c532403580060a3c004920b001e00c4a44800b012600d404a8bc702223b842008ea2806b0024007800300160a3c90581f11d461efc06940098012000400140338002005a018c00f002500260188009001e004c00183a1006610bc021800f0026002c0458037021500ce00780090062000c00983a1051e149c031803700e900c6004876d001e00b4009800d0742185464681591dd100b600780168013000c004800f03d6004c3a183a1006e31c45e38095022201e47524019806e010200bc01700250016012800f0022006400587a7000600c401683dd074227546c080050a222992002c0191396000c0058031005a0e843d389d5006a009489783dd1b0200cc0028a64806b00942f88bc7012a01e48fc4005806200b41b2801900060f743d3800b074227546c08147064e272c2c18025000a129c89785f101120252019c097202900160c0820b00b200149af8d21012a01e470b402d8f4e1db400c858300060c9c49785190302060c4e5802508f600cc04391330daa18044ea9235007a129c016803503ea057a01ec00b095e349401b80cf104601f40748ca7163d00ce3d3847b00661db419380190302060c04e86df25224e8c692803583261c142588141271900ce28c8327275e00cc3c794f28063000c00c800b08f61e9c01e802700561b5430080d10189009e001800b003206044e5802508f6122c3d3918518c249149e4942d063634840a682f90f3201b40358065178e1b54604860113aa064c01f868f088a2954072873b0456024401380f504c200c422a80348067002c015860113aa00ca01ec47b020100ee42281c103a60322012c0a514220094005803b009e03bc04681eb003e037c5238907108e4b8450c814301c500ee08d8001004a002c508874b009e07ac00f808d148e28dc36587ad120e222442392e11432050c5218a5d084255bc93f4025823600ec000802503d6013a01dc07714221d2c4ff804f01de023406f8907007620ec52e814305ba56dc50c403b920e20ec484882b0236523c10b809929cd009608d8001148e1b5c508874b0f3e009450c8327058e1db41ef8a4f1a12302452f803b05621c1433581cf1e8628e4226808d01ad00ee3218050804b046c000939b140e291c36b8a11004a302452f4025823604bc35e8a3909e20b8c527402180421ea40088025059200f400595f907da0c4c1878311289e00ec53280db008a03ec36a810c808b002c02580da8077002c1648a570076016c5328c610096224201dc03b14ad00f6007803c807700ec80f403d9db2295a012d3cd246e49eca329513221e0094007820100f50096005944d226e00f2010c7a907520eb4012800b00220084630803d010a039ca26922506de11fc0fa83111ddd00960bf800f07521cb439280110042009401d806f00d607e2012c06501ce0e5c6118e89004900ee180842f004b02d4063908280430be40084017801a062200ac6d50dde11dc2f291d0801b00340f5800d002a000c2cd80470a5e004c0c19481000202ac00583270ee602dc27b803b0f4e1854368855f0ab6038491a802128ee009402c80490e0a011400b4049808e0bdc31c80eb082601168d893db00c10096a3b8003004e0a64222801703ea03ac17b40178e0a03640778129002e44bc6c688488043003400180150b36011c2978013000213dc01d86c1008a0544010832d0c76366a010c00300ee0682006c00d001e046c6ba81350c2a184c02b802500023dfc18c8021014a0c1409e400d801a00ec00992250c2a184c012c0571f4500360068049001600940154049801a056c0f140258c2a003453a81ad007649c4309816f00ae4f140128fa301de4d24897834507421cba006c0490bce1854309804d1dc6003408d807100ee047c000404d8a5e0512024c013191a185201dc03b02b6184c519803b00e602c400585bd06b601a4077403b80e60574009402f8312004a015c0b9009900a6829904703a63cc2012c08f0101004e0058013184a1ad464086ad09f2591c3d380bb007232c2009c0190c2a00643098013000601c400c807700ae0002009c039001600a453a80030056004ca6884d30d5237ac01284630d721472009c019001600a453a802b251e014c05692f3014a015c009402b801600a453a8055026e041c00c855d000201dc1da80ef005a327a014c0292622185400c4029800600a400c81eb000200ac30a80550a6e01dc05f83b4805700a400c81eb0016000403b802a8053002c0178029005500be0018529001600a4038935b0076327c07e932d14220ed435886b905e20a3c277806707e2089405040298006006403b807300010066017801921ea01240578029018e14a405a80a901ee295a02ac725064e09aa024c029016a002c01480c70239006635f86b50f5200bc0148cab13ee3224641908f05d2146c25b84cd0a6e) (ReplayFast.packedGroup 4 0x25001e000c0028007014e00040088031000e0e8400283ed00120eac0058001001a00840518a6518c244dc3cc80650cfe092c52a947d0d9a0112006c031000e0e84004800b000a49145324009800200c400383a10592178c00281011de214a4092803105920e8408a9014800f00c44e580070002002c0088031000a002403b80430056318401b8c71009602d404a8bc7004e044477340098002002c008803100124e6c93d824d246a00ac3968725006200147919136801300c4778800b000a00dc4e0807f0a5244340328130800f0004005801100623bc4003802b0a52272c01d8c1a800f00c400280f318c249148c2831b0bf200645e3400180620014003811f001a003c005802f04620004004800500ee0e24a6580288013001c006800f0062001494280090592178c08080388013003c00280310462299400540078062001c9e28614800f00c400280030012003c00f808d03d6002c8c2800700360e8c05394ae800f00c4007800503d6461400587a90a52001a004c003000200141c494cb00ee048a003c03b021d00160038009016a001c0258013002e003c00580051db63eec059801c8013004c00b80030062002400780070016005477e94af18fa44c45328c8d02e9005e00480768027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36137 : (runProg 6 (evenMask 217) (s36137,get4 s36137 0) p36137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h30 h32 h63 h64 h78 h80 h90 h96 h104 h106 h111 h120 h127
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R (R Z7528 u30 30) u111 111),(R u1 Z4 1)⟩,⟨Z833,(R Z4769 u78 78),Z833,Z833⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5872 u63 63) u127 127),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u64 Z2470 64),(R Z6891 u30 30),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3694,(R Z7759 u30 30),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),Z4963,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z6260,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2699 120),(R Z7047 u104 104),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1181,(R (R Z5291 u63 63) u127 127),Z1181,Z1181⟩,⟨(R Z2131 u106 106),(R Z6524 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7176,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z644,(R (R (R Z4311 u63 63) u90 90) u127 127),Z644,Z644⟩,⟨(R u32 Z1407 32),(R (R Z5586 u63 63) u127 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2326,(R Z6758 u104 104),Z2326,Z2326⟩,⟨(R u64 Z3071 64),(R Z7398 u80 80),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z7634,(R u65 Z30 65)⟩,⟨Z897,(R Z4820 u78 78),Z897,Z897⟩,⟨Z1729,Z6022,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6923,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z264,Z3729,(R Z7824 u111 111),Z264⟩,⟨Z1082,(R Z5018 u106 106),Z1082,Z1082⟩,⟨Z1948,(R Z6316 u80 80),Z1948,Z1948⟩,⟨(R u53 Z2731 53),(R Z7071 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z514,(R Z3994 u78 78),Z514,Z514⟩,⟨(R u57 Z1248 57),(R Z5370 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2195,Z6584,Z2195,Z2195⟩,⟨(R u121 Z2932 121),(R Z7200 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z667,(R (R Z4511 u63 63) u127 127),Z667,Z667⟩,⟨Z1476,(R (R Z5701 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2355,(R Z6782 u80 80),Z2355,Z2355⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7429 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3570,(R Z7674 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z956,(R (R Z4866 u78 78) u106 106),Z956,Z956⟩,⟨Z1808,Z6114,Z1808,Z1808⟩,⟨Z2605,Z6973,Z2605,Z2605⟩⟩,⟨⟨Z323,Z3780,Z323,Z323⟩,⟨Z1117,Z5071,Z1117,Z1117⟩,⟨Z1987,(R Z6364 u30 30),Z1987,Z1987⟩,⟨(R u117 Z2751 117),Z7110,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,(R (R (R Z4046 u63 63) u78 78) u127 127),Z546,Z546⟩,⟨Z1341,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨Z2239,(R Z6656 u104 104),Z2239,Z2239⟩,⟨(R u57 Z2948 57),(R Z7287 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z715,Z4625,Z715,Z715⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5767 u63 63) u106 106) u127 127),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2382,Z6825,Z2382,Z2382⟩,⟨(R u64 (R u32 Z3283 32) 64),(R (R (R Z7450 u30 30) u80 80) u111 111),(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3618,Z7714,(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4902 u63 63) u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z6158 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,(R Z7003 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1157,(R (R Z5177 u63 63) u127 127),Z1157,Z1157⟩,⟨(R Z2054 u56 56),Z6486,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2788 117),(R (R Z7134 u30 30) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4150 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1378,Z5506,Z1378,Z1378⟩,⟨Z2276,Z6736,Z2276,Z2276⟩,⟨(R u57 Z3003 57),(R Z7343 u30 30),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z748,(R (R Z4708 u63 63) u127 127),Z748,Z748⟩,⟨Z1593,Z5821,Z1593,Z1593⟩,⟨Z2419,(R Z6846 u30 30),Z2419,Z2419⟩,⟨Z3373,(R (R (R Z7476 u80 80) u104 104) u111 111),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,(R Z7572 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4784 u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5972 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2474 64),(R Z6898 u111 111),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3710,(R Z7773 u111 111),(R u65 Z214 65)⟩,⟨(R u53 Z1043 53),Z4972,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1919,(R Z6284 u111 111),Z1919,Z1919⟩,⟨(R u120 Z2704 120),(R Z7053 u80 80),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z446,Z3877,Z446,Z446⟩,⟨(R u32 Z1193 32),(R (R Z5306 u63 63) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2149,(R Z6538 u30 30),Z2149,Z2149⟩,⟨(R u57 Z2916 57),Z7181,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4368 u63 63) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5665 u106 106),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2342 u111 111),(R Z6764 u80 80),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3088,(R (R Z7408 u80 80) u111 111),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,(R Z7640 u111 111),(R u65 Z34 65)⟩,⟨(R Z914 u90 90),(R Z4838 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1760 u106 106),(R Z6044 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,(R Z6933 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z277,Z3737,Z277,Z277⟩,⟨(R Z1098 u30 30),Z5027,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1970,(R (R Z6326 u80 80) u104 104),Z1970,Z1970⟩,⟨(R u117 Z2737 117),(R (R Z7076 u80 80) u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z525,(R (R Z4009 u78 78) u106 106),Z525,Z525⟩,⟨(R u121 Z1276 121),(R (R Z5379 u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z7223,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4550 u63 63) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1485,(R (R Z5724 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2359,(R (R Z6787 u80 80) u104 104),Z2359,Z2359⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7435 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3577,(R Z7689 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R Z4876 u78 78),Z966,Z966⟩,⟨Z1816,Z6126,Z1816,Z1816⟩,⟨Z2611,(R Z6979 u111 111),Z2611,Z2611⟩⟩,⟨⟨Z330,Z3786,Z330,Z330⟩,⟨Z1124,(R (R Z5101 u63 63) u127 127),Z1124,Z1124⟩,⟨Z2016,Z6394,Z2016,Z2016⟩,⟨(R u53 Z2760 53),(R Z7115 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4056,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5430 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2243,(R Z6680 u111 111),Z2243,Z2243⟩,⟨(R u57 Z2952 57),(R (R Z7297 u30 30) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z719,(R (R Z4648 u63 63) u127 127),Z719,Z719⟩,⟨(R u32 Z1554 32),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2398 u78 78),Z6831,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3323,(R (R Z7455 u80 80) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3671,(R Z7733 u30 30),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),Z4925,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z6196 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,(R Z7010 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z372 68),Z3839,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1163,(R (R Z5191 u63 63) u127 127),Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z6496 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2819 53),Z7140,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z603,(R (R Z4188 u63 63) u127 127),Z603,Z603⟩,⟨Z1388,(R (R Z5541 u63 63) u127 127),Z1388,Z1388⟩,⟨(R Z2289 u106 106),Z6740,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3027 121),Z7349,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4730 u63 63) u127 127),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5831 u63 63) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u64 Z2457 64),(R Z6853 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3382,(R Z7484 u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7586,(R u65 Z22 65)⟩,⟨Z873,(R (R (R (R Z4798 u63 63) u78 78) u90 90) u127 127),Z873,Z873⟩,⟨(R u65 Z1703 65),(R Z5990 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6906,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z228,Z3716,(R (R Z7784 u104 104) u111 111),Z228⟩,⟨(R u117 Z1059 117),(R Z4992 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,(R Z6300 u80 80),Z1931,Z1931⟩,⟨(R u120 Z2709 120),Z7059,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z459,Z3889,Z459,Z459⟩,⟨(R u120 Z1215 120),(R Z5319 u90 90),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2158,(R Z6550 u30 30),Z2158,Z2158⟩,⟨(R u57 Z2921 57),(R Z7191 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z653,Z4397,Z653,Z653⟩,⟨Z1447,Z5677,Z1447,Z1447⟩,⟨(R Z2347 u111 111),Z6770,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3098,(R Z7418 u80 80),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3538,Z7656,(R u4 (R u1 Z39 1) 4)⟩,⟨Z930,(R Z4843 u78 78),Z930,Z930⟩,⟨(R Z1764 u106 106),(R Z6062 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,(R Z6937 u80 80),Z2581,Z2581⟩⟩,⟨⟨Z291,Z3750,Z291,Z291⟩,⟨Z1104,(R (R Z5035 u63 63) u127 127),Z1104,Z1104⟩,⟨(R Z1974 u104 104),(R Z6336 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2741 117),(R Z7080 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z532,(R Z4024 u78 78),Z532,Z532⟩,⟨(R Z1282 u90 90),(R Z5394 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,Z6612,Z2217,Z2217⟩,⟨(R u121 Z2940 121),(R Z7238 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z707,(R (R (R Z4585 u63 63) u106 106) u127 127),Z707,Z707⟩,⟨Z1496,(R (R Z5746 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2363,(R Z6796 u30 30),Z2363,Z2363⟩,⟨Z3204,(R Z7439 u80 80),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,(R Z7693 u30 30),(R u4 Z158 4)⟩,⟨Z970,(R Z4883 u78 78),Z970,Z970⟩,⟨(R u4 Z1827 4),(R Z6132 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,(R Z6989 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3792,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,(R (R Z5147 u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R Z2027 u104 104) u111 111),Z6414,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7123,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4084 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1364,Z1364⟩,⟨Z2248,(R Z6716 u80 80),Z2248,Z2248⟩,⟨(R u57 Z2956 57),(R Z7302 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z723,(R (R Z4671 u63 63) u127 127),Z723,Z723⟩,⟨(R u32 Z1559 32),Z5793,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2403,Z6837,Z2403,Z2403⟩,⟨Z3337,(R Z7459 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3679,(R Z7739 u30 30),(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R Z4937 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z6224 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2674,(R (R Z7024 u104 104) u111 111),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1169,(R (R Z5221 u63 63) u127 127),Z1169,Z1169⟩,⟨(R u57 Z2095 57),Z6506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7148,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z619,(R (R Z4250 u63 63) u127 127),Z619,Z619⟩,⟨Z1392,Z5563,Z1392,Z1392⟩,⟨(R Z2294 u106 106),(R Z6745 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3040 121),(R (R Z7359 u30 30) u111 111),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z762,(R Z4736 u78 78),Z762,Z762⟩,⟨(R u32 Z1612 32),(R (R Z5846 u63 63) u127 127),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2462 64),(R (R Z6871 u104 104) u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3417,(R Z7502 u30 30),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R (R Z7594 u30 30) u111 111),(R u65 Z26 65)⟩,⟨Z885,(R (R (R Z4812 u63 63) u78 78) u127 127),Z885,Z885⟩,⟨Z1720,Z6002,Z1720,Z1720⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6913,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z248,Z3722,(R Z7797 u104 104),Z248⟩,⟨(R u117 Z1067 117),Z5006,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,(R Z6308 u80 80),Z1939,Z1939⟩,⟨(R u53 Z2722 53),Z7064,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z3985 u78 78) u90 90),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1229 u96 96),(R Z5333 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2162,(R (R Z6560 u30 30) u111 111),Z2162,Z2162⟩,⟨(R u57 Z2928 57),(R Z7195 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z659,(R Z4476 u106 106),Z659,Z659⟩,⟨(R Z1472 u30 30),(R (R Z5686 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2351,Z6775,Z2351,Z2351⟩,⟨(R Z3103 u128 128),(R Z7425 u80 80),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3564,(R Z7664 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z945,(R (R (R Z4858 u63 63) u78 78) u127 127),Z945,Z945⟩,⟨Z1796,(R Z6080 u104 104),Z1796,Z1796⟩,⟨Z2600,(R Z6942 u80 80),Z2600,Z2600⟩⟩,⟨⟨Z315,Z3758,Z315,Z315⟩,⟨Z1110,(R (R Z5046 u63 63) u127 127),Z1110,Z1110⟩,⟨Z1982,Z6358,Z1982,Z1982⟩,⟨(R u117 Z2745 117),Z7091,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z541,(R Z4030 u78 78),Z541,Z541⟩,⟨(R Z1311 u30 30),(R Z5401 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2225,Z6636,Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z7253 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z711,Z4616,Z711,Z711⟩,⟨Z1535,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1535,Z1535⟩,⟨Z2367,Z6818,Z2367,Z2367⟩,⟨(R Z3208 u128 128),(R (R Z7445 u30 30) u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,(R Z7699 u104 104),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R Z4889 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6142,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,(R Z6997 u30 30),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1141,Z5159,Z1141,Z1141⟩,⟨Z2032,Z6442,Z2032,Z2032⟩,⟨(R u117 Z2784 117),(R Z7129 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4116,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1373,(R (R Z5487 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2268,Z6727,Z2268,Z2268⟩,⟨(R (R Z2998 u90 90) u106 106),Z7335,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z729,(R (R Z4692 u63 63) u127 127),Z729,Z729⟩,⟨Z1567,(R (R Z5806 u63 63) u127 127),Z1567,Z1567⟩,⟨Z2410,(R (R Z6842 u30 30) u104 104),Z2410,Z2410⟩,⟨Z3353,(R (R Z7468 u80 80) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3689,(R (R Z7751 u30 30) u111 111),(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z6249,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2692 u56 56),Z7042,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R Z5270 u106 106),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z6514,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2892 120),(R Z7164 u111 111),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z638,(R Z4281 u90 90),Z638,Z638⟩,⟨Z1398,Z5574,Z1398,Z1398⟩,⟨Z2318,Z6752,Z2318,Z2318⟩,⟨Z3061,(R Z7384 u104 104),Z3061,Z3061⟩⟩,⟨⟨(R u32 Z774 32),(R Z4745 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5861 u63 63) u127 127),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2466 64),Z6885,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3441,(R Z7512 u30 30),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R Z7536 u111 111),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4770 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5957,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u64 Z2471 64),Z6892,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3696,(R (R Z7763 u30 30) u111 111),(R u65 Z208 65)⟩,⟨(R u53 Z1033 53),(R (R Z4965 u63 63) u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),(R Z6272 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2700,Z7049,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨Z2138,Z6525,Z2138,Z2138⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z7177,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨Z645,(R (R (R Z4312 u63 63) u90 90) u127 127),Z645,Z645⟩,⟨Z1429,(R (R Z5662 u63 63) u127 127),Z1429,Z1429⟩,⟨Z2328,Z6760,Z2328,Z2328⟩,⟨Z3076,(R Z7399 u80 80),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7635,(R u65 Z31 65)⟩,⟨Z903,(R Z4821 u78 78),Z903,Z903⟩,⟨Z1734,Z6036,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6928,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z270,Z3730,(R Z7833 u104 104),Z270⟩,⟨Z1088,(R Z5019 u106 106),Z1088,Z1088⟩,⟨Z1949,(R Z6318 u80 80),Z1949,Z1949⟩,⟨(R u53 Z2732 53),(R (R Z7072 u30 30) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z515,(R Z3996 u78 78),Z515,Z515⟩,⟨(R u57 Z1250 57),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,(R Z6590 u111 111),Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z7204,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,(R (R Z4512 u63 63) u127 127),Z670,Z670⟩,⟨Z1478,(R (R Z5706 u63 63) u127 127),Z1478,Z1478⟩,⟨Z2356,(R (R Z6783 u30 30) u80 80),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7430 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3572,(R (R Z7675 u104 104) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z958,(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),Z958,Z958⟩,⟨Z1813,Z6118,Z1813,Z1813⟩,⟨Z2607,Z6974,Z2607,Z2607⟩⟩,⟨⟨Z327,Z3782,Z327,Z327⟩,⟨Z1118,(R (R Z5072 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1995,Z6368,Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z7111,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4047 u63 63) u78 78) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R Z5415 u90 90),Z1346,Z1346⟩,⟨(R Z2240 u111 111),(R (R Z6662 u104 104) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2949 57),(R Z7293 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z716,Z4644,Z716,Z716⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5768 u106 106),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2388,(R Z6826 u111 111),Z2388,Z2388⟩,⟨(R u64 (R (R Z3285 u56 56) u63 63) 64),(R (R Z7451 u30 30) u80 80),(R u64 (R (R Z3285 u56 56) u63 63) 64),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,(R Z7718 u104 104),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4903 u63 63) u78 78) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z7005,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z353 4),Z3833,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1158,(R (R Z5182 u63 63) u127 127),Z1158,Z1158⟩,⟨(R Z2055 u56 56),(R Z6493 u30 30),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2789 117),(R Z7135 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4185 u63 63) u127 127),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1379,(R (R Z5507 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2278,Z6737,Z2278,Z2278⟩,⟨(R u57 Z3013 57),Z7344,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4725 u63 63) u127 127),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1596,(R (R Z5822 u63 63) u127 127),Z1596,Z1596⟩,⟨(R Z2424 u63 63),Z6848,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3375,(R Z7479 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R Z7575 u111 111),(R u1 Z18 1)⟩,⟨Z859,(R (R Z4785 u78 78) u90 90),Z859,Z859⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2476,Z6901,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z218 65),Z3712,(R Z7776 u104 104),(R u65 Z218 65)⟩,⟨(R u117 Z1053 117),Z4973,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6286,Z1924,Z1924⟩,⟨(R u120 Z2705 120),Z7056,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z450,Z3878,Z450,Z450⟩,⟨(R u32 Z1196 32),(R (R Z5311 u63 63) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2151,(R Z6542 u30 30),Z2151,Z2151⟩,⟨(R u57 Z2917 57),Z7184,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4373,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5669 u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2344 u111 111),Z6767,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3092,(R Z7411 u80 80),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3531,(R Z7648 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z915 u90 90),(R (R Z4839 u78 78) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨Z2572,(R Z6934 u80 80),Z2572,Z2572⟩⟩,⟨⟨(R Z279 u78 78),Z3738,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1100 u30 30),(R (R Z5028 u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1971 u104 104),(R (R Z6328 u80 80) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2738 117),(R Z7077 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z526,(R (R Z4012 u78 78) u106 106),Z526,Z526⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6604,Z2210,Z2210⟩,⟨(R u121 Z2937 121),Z7230,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4552 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1487,(R (R Z5731 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2360,(R Z6788 u80 80),Z2360,Z2360⟩,⟨Z3158,(R Z7436 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3579,(R Z7690 u30 30),(R u4 Z149 4)⟩,⟨Z967,(R Z4880 u78 78),Z967,Z967⟩,⟨Z1817,Z6127,Z1817,Z1817⟩,⟨Z2613,(R Z6982 u30 30),Z2613,Z2613⟩⟩,⟨⟨Z332,Z3787,Z332,Z332⟩,⟨Z1125,(R (R Z5114 u63 63) u127 127),Z1125,Z1125⟩,⟨Z2022,Z6406,Z2022,Z2022⟩,⟨(R u53 Z2761 53),(R Z7118 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4060 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,(R (R Z5453 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2244,Z6682,Z2244,Z2244⟩,⟨(R u57 Z2953 57),(R Z7298 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z720,Z4649,Z720,Z720⟩,⟨(R u32 Z1555 32),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6834,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3327,(R Z7456 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3674,(R (R Z7735 u30 30) u104 104),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R Z4927 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z6208,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,(R Z7013 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z3840,(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1164,(R (R Z5192 u63 63) u127 127),Z1164,Z1164⟩,⟨(R u57 Z2089 57),Z6498,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2822 53),Z7141,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z609,Z4228,Z609,Z609⟩,⟨Z1389,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1389,Z1389⟩,⟨(R Z2290 u106 106),(R Z6742 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3028 121),(R Z7350 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4732 u63 63) u127 127),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5836 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2459,Z6854,Z2459,Z2459⟩,⟨Z3386,(R (R Z7486 u80 80) u111 111),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,(R Z7588 u30 30),(R u65 Z23 65)⟩,⟨Z877,(R Z4799 u78 78),Z877,Z877⟩,⟨Z1706,(R Z5992 u30 30),Z1706,Z1706⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R Z6907 u30 30),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z237,Z3718,Z7787,Z237⟩,⟨(R u117 Z1062 117),Z4997,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1933,(R Z6302 u80 80),Z1933,Z1933⟩,⟨(R u120 Z2710 120),Z7060,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z462,Z3890,Z462,Z462⟩,⟨(R u120 Z1218 120),(R Z5320 u90 90),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2159,(R Z6552 u30 30),Z2159,Z2159⟩,⟨(R u57 Z2922 57),(R (R Z7192 u30 30) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z654,(R (R Z4418 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1469 u30 30),(R (R Z5679 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z6772,Z2348,Z2348⟩,⟨(R Z3099 u128 128),(R (R Z7420 u80 80) u111 111),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3540,(R Z7657 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,(R Z4846 u78 78),Z935,Z935⟩,⟨Z1765,(R Z6064 u30 30),Z1765,Z1765⟩,⟨Z2582,(R Z6939 u80 80),Z2582,Z2582⟩⟩,⟨⟨Z301,Z3753,Z301,Z301⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨Z1975,(R (R Z6338 u80 80) u111 111),Z1975,Z1975⟩,⟨(R u117 Z2742 117),(R Z7085 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z535,(R Z4025 u78 78),Z535,Z535⟩,⟨Z1296,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1296,Z1296⟩,⟨Z2219,Z6622,Z2219,Z2219⟩,⟨(R u121 Z2941 121),Z7239,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z708,(R (R (R Z4586 u63 63) u106 106) u127 127),Z708,Z708⟩,⟨Z1497,(R (R Z5751 u63 63) u127 127),Z1497,Z1497⟩,⟨Z2364,Z6797,Z2364,Z2364⟩,⟨(R Z3205 u128 128),(R Z7440 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3594,(R (R Z7694 u30 30) u111 111),(R u68 Z159 68)⟩,⟨(R u4 Z973 4),(R Z4884 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6134,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,(R Z6992 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3799,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,(R Z5148 u106 106),Z1134,Z1134⟩,⟨(R (R Z2028 u104 104) u111 111),Z6416,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7124,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4088,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1368,Z5474,Z1368,Z1368⟩,⟨Z2254,Z6720,Z2254,Z2254⟩,⟨(R u121 Z2973 121),(R Z7303 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,(R (R Z4672 u63 63) u127 127),Z724,Z724⟩,⟨(R u32 Z1561 32),(R (R Z5795 u63 63) u127 127),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2405,(R Z6839 u30 30),Z2405,Z2405⟩,⟨Z3341,(R (R Z7462 u80 80) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z175,Z3683,(R Z7741 u30 30),Z175⟩,⟨(R u68 Z1012 68),(R (R Z4942 u90 90) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z6226,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2675,(R Z7028 u111 111),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z415 65),Z3860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1172,(R (R Z5234 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u57 Z2100 57),Z6508,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2844 117),(R Z7149 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z620,(R (R Z4251 u63 63) u127 127),Z620,Z620⟩,⟨Z1393,Z5564,Z1393,Z1393⟩,⟨Z2295,Z6746,Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z7364 u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4737 u78 78),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5851 u63 63) u127 127),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2463,Z6874,Z2463,Z2463⟩,⟨Z3422,Z7505,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7602 u111 111),(R u65 Z27 65)⟩,⟨Z887,(R Z4814 u78 78),Z887,Z887⟩,⟨Z1723,Z6004,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6914 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z249,Z3725,(R Z7800 u111 111),Z249⟩,⟨(R u117 Z1069 117),(R (R Z5011 u63 63) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1940,(R (R Z6310 u30 30) u80 80),Z1940,Z1940⟩,⟨(R u53 Z2724 53),(R Z7065 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z3986 u78 78) u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1235,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨Z2189,(R Z6562 u30 30),Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R (R Z7196 u80 80) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z661,Z4489,Z661,Z661⟩,⟨Z1473,Z5691,Z1473,Z1473⟩,⟨Z2352,(R Z6776 u111 111),Z2352,Z2352⟩,⟨(R Z3104 u128 128),(R Z7426 u80 80),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R Z7667 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z947,(R (R Z4860 u78 78) u106 106),Z947,Z947⟩,⟨Z1802,(R Z6092 u111 111),Z1802,Z1802⟩,⟨Z2601,(R (R Z6943 u80 80) u111 111),Z2601,Z2601⟩⟩,⟨⟨Z316,Z3763,Z316,Z316⟩,⟨Z1113,(R (R Z5050 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1984,Z6359,Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z7095,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z543,(R Z4032 u78 78),Z543,Z543⟩,⟨Z1312,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1312,Z1312⟩,⟨(R Z2236 u111 111),(R Z6642 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2945 121),(R (R Z7254 u30 30) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z712,(R (R Z4618 u63 63) u127 127),Z712,Z712⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5761 u106 106),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2368,Z6821,Z2368,Z2368⟩,⟨Z3209,(R (R (R Z7447 u30 30) u80 80) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3614,Z7701,(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R Z4891 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z6146 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,(R (R Z6998 u30 30) u111 111),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z346 4),Z3808,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1146,Z5162,Z1146,Z1146⟩,⟨Z2034,Z6450,Z2034,Z2034⟩,⟨(R u117 Z2785 117),(R (R Z7131 u30 30) u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4118 u63 63) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1374,(R (R Z5493 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2273,Z6732,Z2273,Z2273⟩,⟨Z2999,(R Z7337 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z742,Z4704,Z742,Z742⟩,⟨Z1570,(R (R Z5810 u63 63) u127 127),Z1570,Z1570⟩,⟨Z2412,(R Z6843 u30 30),Z2412,Z2412⟩,⟨Z3355,(R (R Z7471 u80 80) u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3690,(R (R Z7754 u30 30) u104 104),(R u1 Z186 1)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6250,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2693 120),(R Z7043 u30 30),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1178,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z6517,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2898 120),(R Z7167 u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z639,(R Z4288 u90 90),Z639,Z639⟩,⟨(R u32 Z1401 32),(R (R Z5576 u63 63) u127 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2319,Z6753,Z2319,Z2319⟩,⟨Z3062,Z7388,Z3062,Z3062⟩⟩,⟨⟨Z780,(R Z4749 u78 78),Z780,Z780⟩,⟨(R u32 Z1623 32),(R (R Z5862 u63 63) u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2467,(R Z6886 u80 80),Z2467,Z2467⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z7570,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4778 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,Z5958,Z1680,Z1680⟩,⟨Z2472,(R Z6895 u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3707,Z7771,(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),Z4967,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6276,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2701,(R Z7050 u111 111),Z2701,Z2701⟩⟩,⟨⟨Z436,Z3875,Z436,Z436⟩,⟨(R u32 Z1184 32),(R (R Z5297 u63 63) u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2141,Z6526,Z2141,Z2141⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z7178 u30 30),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4337,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1430,(R Z5663 u106 106),Z1430,Z1430⟩,⟨Z2330,(R Z6761 u111 111),Z2330,Z2330⟩,⟨Z3086,(R (R Z7401 u30 30) u80 80),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R Z7637 u104 104),(R u65 Z32 65)⟩,⟨(R Z911 u90 90),(R Z4823 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1744,Z6040,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6929 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3733,(R (R Z7834 u104 104) u111 111),(R Z275 u78 78)⟩,⟨Z1095,(R (R (R Z5020 u63 63) u106 106) u127 127),Z1095,Z1095⟩,⟨Z1959,(R Z6322 u80 80),Z1959,Z1959⟩,⟨(R u53 Z2735 53),(R Z7073 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z518,(R Z4002 u78 78),Z518,Z518⟩,⟨(R u57 Z1251 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,(R Z6592 u111 111),Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R Z7217 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z675 u30 30),Z4528,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1479,(R (R Z5707 u63 63) u127 127),Z1479,Z1479⟩,⟨Z2357,(R Z6784 u80 80),Z2357,Z2357⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7431 u80 80) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3574,Z7678,(R u68 (R u65 Z116 65) 68)⟩,⟨Z961,(R Z4869 u78 78),Z961,Z961⟩,⟨Z1814,Z6121,Z1814,Z1814⟩,⟨Z2608,Z6975,Z2608,Z2608⟩⟩,⟨⟨Z328,Z3783,Z328,Z328⟩,⟨Z1119,(R (R (R Z5087 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨Z1998,Z6370,Z1998,Z1998⟩,⟨(R u53 Z2758 53),(R Z7112 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4048 u63 63) u78 78) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1347,Z1347⟩,⟨(R Z2241 u111 111),(R (R Z6664 u104 104) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2950 57),(R Z7295 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,(R (R Z4645 u63 63) u127 127),Z717,Z717⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5772 u106 106),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6829 u30 30),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3317,(R Z7453 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3629,(R Z7719 u104 104),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),Z4909,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6174 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,(R Z7006 u111 111),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z361 68),Z3835,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1160,(R (R Z5186 u63 63) u127 127),Z1160,Z1160⟩,⟨(R Z2056 u56 56),(R Z6494 u30 30),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2806,Z7137,Z2806,Z2806⟩⟩,⟨⟨Z599,(R (R Z4186 u63 63) u127 127),Z599,Z599⟩,⟨Z1384,(R (R Z5508 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2285,(R Z6738 u30 30),Z2285,Z2285⟩,⟨(R u57 Z3014 57),(R Z7347 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4726 u63 63) u127 127),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R Z1600 u96 96),Z5825,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2426 u63 63),(R Z6850 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3376,(R (R Z7480 u80 80) u111 111),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,(R Z7578 u30 30),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4792 u78 78) u90 90),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5985,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6902 u80 80),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3713,(R Z7779 u111 111),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),Z4976,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,(R Z6294 u80 80),Z1925,Z1925⟩,⟨Z2706,Z7057,Z2706,Z2706⟩⟩,⟨⟨Z452,Z3879,Z452,Z452⟩,⟨(R Z1205 u56 56),(R (R Z5312 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2154,(R (R Z6546 u30 30) u104 104),Z2154,Z2154⟩,⟨(R u57 Z2918 57),(R Z7185 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4381 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1445 u96 96),(R Z5670 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2345 u111 111),Z6768,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3093,(R (R Z7413 u30 30) u80 80),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3533,(R (R Z7649 u30 30) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z916 u90 90),(R Z4841 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1762 u106 106),Z6058,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2573,(R Z6935 u80 80),Z2573,Z2573⟩⟩,⟨⟨(R Z280 u78 78),Z3739,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1101 u30 30),Z5029,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1972 u104 104),(R Z6330 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2739 117),(R Z7078 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z529,(R Z4016 u78 78),Z529,Z529⟩,⟨(R u121 Z1279 121),(R Z5383 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z6606 u104 104),Z2212,Z2212⟩,⟨(R u121 Z2938 121),(R Z7232 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z705,(R Z4557 u106 106),Z705,Z705⟩,⟨Z1490,(R (R Z5737 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2361,(R Z6789 u80 80),Z2361,Z2361⟩,⟨(R Z3183 u30 30),(R Z7437 u80 80),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3589,(R (R Z7691 u30 30) u104 104),(R u4 Z150 4)⟩,⟨Z968,(R Z4881 u78 78),Z968,Z968⟩,⟨Z1818,Z6128,Z1818,Z1818⟩,⟨Z2618,Z6983,Z2618,Z2618⟩⟩,⟨⟨Z333,Z3789,Z333,Z333⟩,⟨Z1126,Z5132,Z1126,Z1126⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6410 u30 30),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u53 Z2762 53),Z7119,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4063,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1359,Z5461,Z1359,Z1359⟩,⟨Z2245,(R Z6692 u111 111),Z2245,Z2245⟩,⟨(R u57 Z2954 57),(R Z7300 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z721,Z4651,Z721,Z721⟩,⟨(R u32 Z1556 32),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6835,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3331,(R Z7457 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3675,(R Z7737 u30 30),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),Z4931,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z6212 u104 104),Z1871,Z1871⟩,⟨Z2668,(R Z7019 u111 111),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1165,(R Z5201 u90 90),Z1165,Z1165⟩,⟨(R u57 Z2091 57),Z6500,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7142 u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z615,Z4248,Z615,Z615⟩,⟨Z1390,(R (R Z5558 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2291 u106 106),Z6743,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3029 121),(R Z7353 u30 30),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z760,(R Z4734 u78 78),Z760,Z760⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5837 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u64 Z2460 64),(R Z6860 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3390,Z7490,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3477,(R Z7589 u30 30),(R u65 Z24 65)⟩,⟨Z879,(R Z4807 u78 78),Z879,Z879⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z6908,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z243,Z3719,(R Z7788 u111 111),Z243⟩,⟨(R u117 Z1064 117),Z5000,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,(R Z6305 u80 80),Z1935,Z1935⟩,⟨Z2716,(R Z7062 u104 104),Z2716,Z2716⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z3982 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u120 Z1221 120),(R Z5325 u90 90),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2160,(R Z6554 u30 30),Z2160,Z2160⟩,⟨(R u57 Z2926 57),(R Z7193 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z656,(R (R Z4420 u63 63) u127 127),Z656,Z656⟩,⟨(R Z1470 u30 30),Z5680,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2349,(R Z6773 u104 104),Z2349,Z2349⟩,⟨(R Z3100 u128 128),(R Z7423 u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,Z7660,(R u68 (R u65 Z63 65) 68)⟩,⟨Z938,(R Z4847 u78 78),Z938,Z938⟩,⟨Z1771,Z6068,Z1771,Z1771⟩,⟨Z2585,(R (R Z6940 u80 80) u104 104),Z2585,Z2585⟩⟩,⟨⟨Z303,Z3754,Z303,Z303⟩,⟨Z1107,(R (R Z5041 u63 63) u127 127),Z1107,Z1107⟩,⟨(R Z1976 u104 104),(R (R Z6340 u80 80) u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2743 117),Z7086,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z538,(R Z4026 u78 78),Z538,Z538⟩,⟨Z1302,(R Z5397 u90 90),Z1302,Z1302⟩,⟨Z2223,(R Z6630 u104 104),Z2223,Z2223⟩,⟨(R u121 Z2942 121),(R Z7245 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z709,(R (R (R Z4587 u63 63) u106 106) u127 127),Z709,Z709⟩,⟨Z1498,(R (R Z5752 u63 63) u127 127),Z1498,Z1498⟩,⟨Z2365,Z6807,Z2365,Z2365⟩,⟨(R Z3206 u128 128),(R (R Z7441 u80 80) u111 111),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3595,(R Z7695 u30 30),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),(R Z4887 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6136,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,(R Z6994 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3800,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,(R Z5154 u106 106),Z1135,Z1135⟩,⟨(R Z2029 u111 111),Z6424,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7125 u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4096,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1370,(R (R Z5480 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2264,Z6722,Z2264,Z2264⟩,⟨(R u121 Z2974 121),(R (R Z7304 u80 80) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z725,(R (R Z4689 u63 63) u127 127),Z725,Z725⟩,⟨Z1564,Z5797,Z1564,Z1564⟩,⟨Z2406,(R Z6840 u30 30),Z2406,Z2406⟩,⟨Z3351,(R Z7464 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3684,(R Z7744 u30 30),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R Z4945 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z6234 u80 80),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2680,(R Z7031 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1175,(R (R Z5257 u63 63) u127 127),Z1175,Z1175⟩,⟨(R u57 Z2102 57),(R Z6510 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),(R (R Z7160 u104 104) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z625,(R (R Z4252 u63 63) u127 127),Z625,Z625⟩,⟨Z1394,(R (R Z5565 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2299,Z6748,Z2299,Z2299⟩,⟨Z3052,Z7366,Z3052,Z3052⟩⟩,⟨⟨(R u32 Z770 32),(R Z4739 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1614 32),(R (R Z5852 u63 63) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u64 Z2464 64),(R Z6875 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3425,(R Z7506 u104 104),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7618 u104 104),(R u65 Z28 65)⟩,⟨Z891,(R Z4818 u78 78),Z891,Z891⟩,⟨Z1724,(R Z6006 u104 104),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6917 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z250,Z3726,Z7801,Z250⟩,⟨Z1070,(R Z5012 u106 106),Z1070,Z1070⟩,⟨Z1942,(R (R Z6312 u30 30) u80 80),Z1942,Z1942⟩,⟨(R u53 Z2725 53),(R Z7068 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z493,(R (R Z3988 u78 78) u90 90),Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2190,(R Z6578 u104 104),Z2190,Z2190⟩,⟨(R u121 Z2930 121),(R Z7198 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z663,(R (R Z4509 u63 63) u127 127),Z663,Z663⟩,⟨Z1474,(R (R Z5692 u63 63) u127 127),Z1474,Z1474⟩,⟨Z2353,(R Z6779 u80 80),Z2353,Z2353⟩,⟨Z3105,(R Z7427 u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,(R Z7670 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z952,(R (R Z4861 u78 78) u106 106),Z952,Z952⟩,⟨Z1803,Z6094,Z1803,Z1803⟩,⟨Z2602,Z6950,Z2602,Z2602⟩⟩,⟨⟨Z317,Z3775,Z317,Z317⟩,⟨Z1114,(R (R Z5055 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1985,Z6360,Z1985,Z1985⟩,⟨(R u117 Z2748 117),(R Z7097 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z544,(R Z4044 u78 78),Z544,Z544⟩,⟨(R Z1313 u30 30),(R Z5405 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2237 u111 111),(R Z6644 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2946,Z7261,Z2946,Z2946⟩⟩,⟨⟨Z713,(R (R Z4619 u63 63) u127 127),Z713,Z713⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5765 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2376,Z6822,Z2376,Z2376⟩,⟨(R u64 (R u32 Z3277 32) 64),(R (R Z7448 u30 30) u80 80),(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3616,(R Z7702 u111 111),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4893 u63 63) u78 78) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R Z6148 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z7001,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z347 4),Z3809,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1151,(R (R Z5164 u63 63) u127 127),Z1151,Z1151⟩,⟨Z2052,(R Z6454 u30 30),Z2052,Z2052⟩,⟨(R u117 Z2786 117),(R Z7132 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4120 u63 63) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1375,(R (R Z5498 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2274,(R Z6733 u80 80),Z2274,Z2274⟩,⟨(R u57 Z3001 57),Z7339,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z743,(R (R Z4705 u63 63) u127 127),Z743,Z743⟩,⟨Z1590,(R (R Z5815 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2414,(R Z6844 u30 30),Z2414,Z2414⟩,⟨Z3357,(R (R Z7474 u80 80) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3691,(R (R Z7755 u30 30) u104 104),(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),(R Z4956 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z6254 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,Z7044,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1179,Z5278,Z1179,Z1179⟩,⟨(R u121 Z2126 121),Z6519,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z7168,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z640,(R (R (R Z4309 u63 63) u90 90) u127 127),Z640,Z640⟩,⟨Z1404,(R (R Z5580 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2320,(R Z6754 u30 30),Z2320,Z2320⟩,⟨(R u64 Z3069 64),(R Z7392 u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4750 u63 63) u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5867 u63 63) u127 127),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2468 64),Z6889,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3451,Z7520,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3462,Z7571,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4783 u63 63) u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5970 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2473 64),Z6897,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3708,Z7772,(R u65 Z213 65)⟩,⟨(R u53 Z1041 53),(R Z4969 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z6280,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2703 120),Z7051,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,⟨(R u32 Z1190 32),(R (R Z5302 u63 63) u127 127),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2147,(R Z6536 u30 30),Z2147,Z2147⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z7179,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4366 u63 63) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5664 u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2339,Z6762,Z2339,Z2339⟩,⟨Z3087,(R Z7402 u80 80),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3528,Z7639,(R u65 Z33 65)⟩,⟨Z913,(R (R (R Z4825 u63 63) u78 78) u127 127),Z913,Z913⟩,⟨Z1750,(R Z6042 u80 80),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6932 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3735,(R (R Z7837 u104 104) u111 111),(R Z276 u78 78)⟩,⟨(R Z1097 u30 30),Z5026,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,(R Z6324 u80 80),Z1968,Z1968⟩,⟨(R u53 Z2736 53),(R Z7074 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z523,(R Z4008 u78 78),Z523,Z523⟩,⟨(R u121 Z1274 121),(R (R Z5376 u90 90) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2199,Z6594,Z2199,Z2199⟩,⟨(R u121 Z2935 121),Z7220,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z676 u30 30),Z4548,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1481,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1481,Z1481⟩,⟨Z2358,(R Z6785 u80 80),Z2358,Z2358⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7434 u30 30) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3575,(R Z7688 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z964,(R (R (R Z4875 u63 63) u78 78) u127 127),Z964,Z964⟩,⟨Z1815,Z6125,Z1815,Z1815⟩,⟨Z2610,(R Z6976 u104 104),Z2610,Z2610⟩⟩,⟨⟨Z329,Z3784,Z329,Z329⟩,⟨Z1120,Z5100,Z1120,Z1120⟩,⟨Z2003,(R Z6378 u104 104),Z2003,Z2003⟩,⟨(R u53 Z2759 53),Z7114,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4052,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1348,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1348,Z1348⟩,⟨Z2242,Z6673,Z2242,Z2242⟩,⟨(R u57 Z2951 57),(R Z7296 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z718,(R (R Z4646 u63 63) u127 127),Z718,Z718⟩,⟨Z1553,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1553,Z1553⟩,⟨(R (R Z2397 u78 78) u106 106),Z6830,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3321,(R Z7454 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3641,Z7728,(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R (R Z4920 u63 63) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z6176 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2663,Z7009,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z366 68),Z3837,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,Z5190,Z1161,Z1161⟩,⟨Z2083,(R Z6495 u30 30),Z2083,Z2083⟩,⟨(R u53 Z2818 53),(R Z7139 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z602,(R (R Z4187 u63 63) u127 127),Z602,Z602⟩,⟨Z1386,(R (R Z5531 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2287,Z6739,Z2287,Z2287⟩,⟨(R u57 Z3015 57),Z7348,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4729 u63 63) u127 127),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5827 u63 63) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2454,Z6852,Z2454,Z2454⟩,⟨Z3380,(R (R Z7483 u80 80) u111 111),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7580,(R u65 Z21 65)⟩,⟨Z871,(R (R Z4793 u78 78) u90 90),Z871,Z871⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u111 111),Z6904,(R (R (R Z2502 u80 80) u104 104) u111 111),(R (R (R Z2502 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z225,Z3715,(R Z7782 u104 104),Z225⟩,⟨(R u117 Z1058 117),(R (R Z4978 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1929,(R Z6298 u80 80),Z1929,Z1929⟩,⟨Z2707,(R Z7058 u30 30),Z2707,Z2707⟩⟩,⟨⟨Z456,Z3881,Z456,Z456⟩,⟨(R u120 Z1212 120),(R Z5316 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2157,(R (R Z6548 u30 30) u104 104),Z2157,Z2157⟩,⟨(R u57 Z2920 57),(R Z7190 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z651,Z4389,Z651,Z651⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R Z5671 u63 63) u106 106) u127 127),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2346,(R Z6769 u30 30),Z2346,Z2346⟩,⟨Z3094,(R (R Z7417 u80 80) u104 104),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3534,(R Z7654 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R Z4842 u78 78),Z917,Z917⟩,⟨(R Z1763 u106 106),Z6060,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,(R (R Z6936 u30 30) u80 80),Z2576,Z2576⟩⟩,⟨⟨Z281,Z3741,Z281,Z281⟩,⟨(R Z1102 u30 30),Z5033,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1973 u104 104),(R Z6332 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2740 117),(R (R Z7079 u80 80) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z531,(R Z4017 u78 78),Z531,Z531⟩,⟨(R u121 Z1280 121),(R (R (R Z5389 u63 63) u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,(R Z6608 u104 104),Z2215,Z2215⟩,⟨(R u121 Z2939 121),(R Z7235 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z706,(R Z4564 u106 106),Z706,Z706⟩,⟨Z1495,(R (R Z5742 u63 63) u127 127),Z1495,Z1495⟩,⟨Z2362,(R (R Z6790 u80 80) u111 111),Z2362,Z2362⟩,⟨Z3203,(R (R Z7438 u80 80) u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3591,(R Z7692 u30 30),(R u4 Z151 4)⟩,⟨Z969,(R (R (R Z4882 u63 63) u78 78) u127 127),Z969,Z969⟩,⟨(R u4 Z1825 4),(R Z6130 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2622,Z6988,Z2622,Z2622⟩⟩,⟨⟨Z334,Z3791,Z334,Z334⟩,⟨Z1127,(R (R Z5137 u63 63) u127 127),Z1127,Z1127⟩,⟨(R Z2026 u104 104),(R Z6412 u30 30),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2763 53),(R Z7122 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4080,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1363,(R (R Z5463 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2246,Z6713,Z2246,Z2246⟩,⟨(R u57 Z2955 57),(R (R Z7301 u80 80) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z722,(R (R Z4670 u63 63) u127 127),Z722,Z722⟩,⟨(R u32 Z1558 32),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2402,(R Z6836 u111 111),Z2402,Z2402⟩,⟨Z3333,(R (R Z7458 u80 80) u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3677,(R (R Z7738 u30 30) u111 111),(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R (R Z4936 u63 63) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z6214,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2669,(R Z7022 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1166,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1166,Z1166⟩,⟨(R u57 Z2093 57),Z6502,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7143,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z618,(R (R Z4249 u63 63) u127 127),Z618,Z618⟩,⟨Z1391,Z5559,Z1391,Z1391⟩,⟨(R Z2292 u106 106),Z6744,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),(R Z7358 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u32 Z761 32),(R (R Z4735 u78 78) u90 90),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u32 Z1611 32),(R (R Z5842 u63 63) u127 127),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2461,(R Z6870 u104 104),Z2461,Z2461⟩,⟨Z3413,Z7499,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3481,(R Z7593 u30 30),(R u65 Z25 65)⟩,⟨Z882,(R Z4810 u78 78),Z882,Z882⟩,⟨Z1718,Z5998,Z1718,Z1718⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6910,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z244,Z3721,(R Z7794 u111 111),Z244⟩,⟨(R u117 Z1065 117),(R (R Z5001 u63 63) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,(R Z6306 u80 80),Z1937,Z1937⟩,⟨(R u53 Z2721 53),Z7063,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z3984 u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u120 Z1224 120),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,(R Z6556 u30 30),Z2161,Z2161⟩,⟨(R u57 Z2927 57),(R Z7194 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z657,(R Z4473 u106 106),Z657,Z657⟩,⟨(R Z1471 u30 30),Z5685,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2350,Z6774,Z2350,Z2350⟩,⟨(R Z3101 u128 128),(R (R Z7424 u30 30) u80 80),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3563,(R Z7661 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z942,(R (R (R Z4848 u63 63) u78 78) u127 127),Z942,Z942⟩,⟨Z1782,Z6074,Z1782,Z1782⟩,⟨Z2598,(R Z6941 u80 80),Z2598,Z2598⟩⟩,⟨⟨Z306,Z3756,Z306,Z306⟩,⟨Z1108,Z5045,Z1108,Z1108⟩,⟨Z1977,(R Z6342 u80 80),Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z7087,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z540,(R Z4028 u78 78),Z540,Z540⟩,⟨(R Z1310 u30 30),(R Z5398 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2224,(R Z6632 u104 104),Z2224,Z2224⟩,⟨(R u121 Z2943 121),(R Z7248 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z710,(R (R (R Z4588 u63 63) u106 106) u127 127),Z710,Z710⟩,⟨Z1499,(R Z5754 u106 106),Z1499,Z1499⟩,⟨Z2366,(R Z6808 u30 30),Z2366,Z2366⟩,⟨(R Z3207 u128 128),(R (R Z7444 u30 30) u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,Z7697,(R u68 Z161 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4888 u63 63) u78 78) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6138,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,(R (R Z6995 u30 30) u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3801,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1137,(R (R (R Z5156 u63 63) u106 106) u127 127),Z1137,Z1137⟩,⟨Z2031,(R Z6428 u104 104),Z2031,Z2031⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7128 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z574 68),Z4104,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1372,Z5485,Z1372,Z1372⟩,⟨Z2267,(R Z6725 u104 104),Z2267,Z2267⟩,⟨(R u121 Z2977 121),Z7332,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z728,(R (R Z4690 u63 63) u127 127),Z728,Z728⟩,⟨Z1565,(R (R Z5801 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2408,(R Z6841 u30 30),Z2408,Z2408⟩,⟨Z3352,(R (R Z7465 u80 80) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3686,(R Z7750 u30 30),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R Z4949 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z6236 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2691 u56 56),(R Z7038 u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),Z3862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1176,(R (R Z5267 u63 63) u127 127),Z1176,Z1176⟩,⟨(R u121 Z2121 121),(R Z6512 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2848 117),Z7163,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z637,(R (R Z4273 u90 90) u106 106),Z637,Z637⟩,⟨(R u32 Z1395 32),(R (R Z5571 u63 63) u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2316,(R Z6749 u80 80),Z2316,Z2316⟩,⟨Z3060,(R Z7367 u111 111),Z3060,Z3060⟩⟩,⟨⟨(R u32 Z772 32),(R Z4744 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5856 u63 63) u127 127),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2465,(R Z6878 u111 111),Z2465,Z2465⟩,⟨Z3427,(R Z7509 u111 111),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7633 u30 30),(R u65 Z29 65)⟩,⟨Z894,(R Z4819 u78 78),Z894,Z894⟩,⟨Z1726,Z6010,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6922 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z251,Z3727,(R (R Z7805 u104 104) u111 111),Z251⟩,⟨Z1076,(R Z5014 u106 106),Z1076,Z1076⟩,⟨Z1945,(R Z6314 u80 80),Z1945,Z1945⟩,⟨(R u53 Z2729 53),(R Z7070 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z512,(R Z3993 u78 78),Z512,Z512⟩,⟨(R u57 Z1242 57),(R Z5366 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z6580 u104 104),Z2194,Z2194⟩,⟨(R u121 Z2931 121),(R (R Z7199 u80 80) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,(R (R Z4510 u63 63) u127 127),Z665,Z665⟩,⟨Z1475,(R (R Z5697 u63 63) u127 127),Z1475,Z1475⟩,⟨Z2354,(R Z6781 u80 80),Z2354,Z2354⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7428 u80 80) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3569,(R Z7673 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z954,(R (R Z4865 u78 78) u106 106),Z954,Z954⟩,⟨Z1805,(R Z6110 u80 80),Z1805,Z1805⟩,⟨Z2604,Z6971,Z2604,Z2604⟩⟩,⟨⟨Z322,Z3778,Z322,Z322⟩,⟨Z1116,(R (R Z5056 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1986,(R Z6362 u30 30),Z1986,Z1986⟩,⟨(R u117 Z2749 117),Z7109,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z545,(R (R (R Z4045 u63 63) u78 78) u127 127),Z545,Z545⟩,⟨(R Z1314 u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2238 u111 111),(R Z6654 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7262 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z714,(R (R Z4620 u63 63) u127 127),Z714,Z714⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5766 u106 106),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2377,(R Z6823 u104 104),Z2377,Z2377⟩,⟨(R u64 (R u32 Z3280 32) 64),(R (R Z7449 u30 30) u80 80),(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3617,Z7708,(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4897 u63 63) u78 78) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z6150,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,Z7002,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z351 4),Z3823,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1153,(R (R Z5171 u63 63) u127 127),Z1153,Z1153⟩,⟨(R Z2053 u56 56),Z6464,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2787 117),(R Z7133 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4149 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1377,(R (R Z5502 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2275,Z6734,Z2275,Z2275⟩,⟨(R u57 Z3002 57),(R Z7340 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z745,(R (R Z4706 u63 63) u127 127),Z745,Z745⟩,⟨Z1591,(R (R Z5816 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2416,(R (R Z6845 u30 30) u111 111),Z2416,Z2416⟩,⟨Z3359,(R (R Z7475 u80 80) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3692,(R (R (R Z7756 u30 30) u104 104) u111 111),(R u65 Z206 65)⟩,⟨(R u53 Z1030 53),Z4960,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),(R Z6256 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2697 120),Z7046,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1180,(R (R Z5284 u63 63) u127 127),Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R Z6522 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7173 u80 80),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z641,(R (R (R Z4310 u63 63) u90 90) u127 127),Z641,Z641⟩,⟨(R u32 Z1406 32),(R (R Z5585 u63 63) u127 127),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2321,Z6755,Z2321,Z2321⟩,⟨(R u64 Z3070 64),Z7393,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4767 u63 63) u78 78) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5868 u63 63) u127 127),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2469,Z6890,Z2469,Z2469⟩,⟨Z3454,(R Z7522 u30 30),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36137 ok36137)
