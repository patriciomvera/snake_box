import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s26012 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139647037456480) (lf 155659) (lf 155659)) (node (lf 90673421238059478307602444) (lf 116555749474388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553310987325458780586000) (lf 1153024868229808142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141304224719069)) (node (node (lf 11476885643) (lf 1135020364117164060) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930775) (lf 1022398488803180558) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691760790363645214744) (lf 1153035863883120662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375405)) (node (node (lf 954846693886673028) (lf 6443188268) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228358193) (lf 1022418281623388198) (lf 4228358193) (lf 4228358193)) (node (lf 15638257833) (lf 120958628397112) (lf 15638257833) (lf 15638257833)) (lf 3424613)) (node (node (lf 11208532131) (lf 7600977394952135344186) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 720654015100207116) (lf 15638012101) (lf 15638012101)) (node (lf 958515) (lf 990906279042613296) (lf 958515) (lf 958515)) (lf 7516553223))) (node (node (node (lf 1597603) (lf 113254932512796) (lf 1597603) (lf 1597603)) (node (lf 1071961176731336846) (lf 117655261151318) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14430134419) (lf 120957017686036) (lf 14430134419) (lf 14430134419)) (lf 1153061709118554302)) (node (node (lf 1216014781417381894) (lf 7516930076) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 105016045559987) (lf 1022420479438716948) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510305367) (lf 6936768489915630878746) (lf 6510305367) (lf 6510305367)) (lf 3391803)) (node (node (lf 3825410069) (lf 9371783757939645825076) (lf 3825410069) (lf 3825410069)) (node (lf 8338874188302428700867) (lf 140752723509296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 120959433703492) (lf 1941731) (lf 1941731)) (lf 3359091)) (node (node (lf 1026919682161262724) (lf 102262098313274) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 120957017620492) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389566549) (lf 1153029269363392572) (lf 8389566549) (lf 8389566549)) (lf 8926216246))) (node (node (node (lf 1368199) (lf 1135006070465789980) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 139646433362010) (lf 12148170915) (lf 12148170915)) (node (lf 134704738771141) (lf 7010609506107596963860) (lf 134704738771141) (lf 134704738771141)) (lf 3195149)) (node (node (lf 14026940559) (lf 1144052852273938460) (lf 14026940559) (lf 14026940559)) (node (lf 33539064504365) (lf 1022413882771505178) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 990899680496353306) (lf 1876195) (lf 1876195)) (lf 3260743)) (node (node (lf 50031738724379) (lf 98963563479092) (lf 50031738724379) (lf 50031738724379)) (node (lf 98530627489893313900199942) (lf 1044959920737026108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 990888686051000356) (lf 7584194637) (lf 7584194637)) (lf 3383707)) (node (node (lf 7046766629) (lf 963882476483821644) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 990895281510252556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800663) (lf 140752253927494) (lf 8523800663) (lf 8523800663)) (lf 112159112429644))) (node (node (node (lf 1253521) (lf 1026922976333217820) (lf 1253521) (lf 1253521)) (node (lf 103915996995749) (lf 1022395190134030348) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839052823) (lf 140752253517844) (lf 5839052823) (lf 5839052823)) (lf 3293463)) (node (node (lf 10403111059) (lf 954875276826345516) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 124808529707088) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273252903) (lf 891803996422455334) (lf 57731273252903) (lf 57731273252903)) (lf 3227993)) (node (node (lf 12819112087) (lf 116554273030198) (lf 12819112087) (lf 12819112087)) (node (lf 4899528773) (lf 1044959921408114758) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 6936804530807277813808) (lf 8523735143) (lf 8523735143)) (lf 9060614172)) (node (node (lf 3959775267) (lf 8486466157483194499150) (lf 3959775267) (lf 3959775267)) (node (lf 113813078204559) (lf 7305577264003856629774) (lf 113813078204559) (lf 113813078204559)) (lf 140753864687800) (lf 117656670568534)))) (node (node (node (node (lf 548899) (lf 1144039658604183652) (lf 548899) (lf 548899)) (node (lf 11879637135) (lf 116555749523540) (lf 11879637135) (lf 11879637135)) (node (lf 114912791199944) (lf 1153049057485979662) (lf 114912791199944) (lf 114912791199944)) (lf 141304224522429)) (node (node (lf 42334217805837) (lf 116554675683356) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 1022408384407977998) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 738678310154043418) (lf 14564384969) (lf 14564384969)) (lf 3244337)) (node (node (lf 1237015) (lf 125351037239340) (lf 1237015) (lf 1237015)) (node (lf 175926021685304) (lf 1022431475763118118) (lf 175926021685304) (lf 175926021685304)) (node (lf 909421) (lf 882808891795603516) (lf 909421) (lf 909421)) (lf 3408231)) (node (node (lf 12013854883) (lf 927843784262795322) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 720657313635139596) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 1153040263674527792) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 954862085975212084))) (node (node (node (lf 303109) (lf 6442811420) (lf 303109) (lf 303109)) (node (lf 62125695672361) (lf 9371972927815693402198) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 6936714443421567451156) (lf 48933972254741) (lf 48933972254741)) (lf 3260675)) (node (node (lf 13892706443) (lf 126450683084828) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 140752723279892) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523620439) (lf 1153018271965249562) (lf 8523620439) (lf 8523620439)) (lf 3522875)) (node (node (lf 10805780631) (lf 9371864822732938641460) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 1022424879901212728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 120959567921222) (lf 1958115) (lf 1958115)) (lf 3252619)) (node (node (lf 10847144904496058220550) (lf 1144016568389992506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 1153011673955860492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852433461) (lf 1153040264479834172) (lf 7852433461) (lf 7852433461)) (lf 8926396470))) (node (node (node (lf 598033) (lf 117653515976732) (lf 598033) (lf 598033)) (node (lf 837768498751226002) (lf 126451354222688) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134705007206549) (lf 1153024868632461332) (lf 134705007206549) (lf 134705007206549)) (lf 3244303)) (node (node (lf 11879587985) (lf 113254932594732) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860077) (lf 1022435873004388378) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 990910675612794906) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 102264984453258) (lf 1144013269855240244) (lf 102264984453258) (lf 102264984453258)) (node (lf 118211393167559) (lf 1022431477373730878) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693613) (lf 8560118002699601379364) (lf 7315693613) (lf 7315693613)) (lf 3539327)) (node (node (lf 11342766245) (lf 112156629221452) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 1153025967607234572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248985321) (lf 1153049061915164752) (lf 17248985321) (lf 17248985321)) (lf 113258758144078))) (node (node (node (lf 1646745) (lf 927853678659469340) (lf 1646745) (lf 1646745)) (node (lf 103916265447573) (lf 124805308317708) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 846764700942696470) (lf 118211661586583) (lf 118211661586583)) (lf 3490077)) (node (node (lf 14161240211) (lf 1135019264605519916) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198964) (lf 127558583844968) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407277777095) (lf 828759099197292592) (lf 131407277777095) (lf 131407277777095)) (lf 3391835)) (node (node (lf 12819062927) (lf 117654187327542) (lf 12819062927) (lf 12819062927)) (node (lf 5436416069) (lf 124809335406672) (lf 5436416069) (lf 5436416069)) (node (lf 1958119) (lf 1153024870511509552) (lf 1958119) (lf 1958119)) (lf 98964972404780)) (node (node (lf 12550758563) (lf 113256140849230) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 990876589946519566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1040507) (lf 125353251864666)))) (node (node (node (node (lf 1138823) (lf 138547391594608) (lf 1138823) (lf 1138823)) (node (lf 16040468623) (lf 9371981933915436531796) (lf 16040468623) (lf 16040468623)) (node (lf 1728595) (lf 990876590349172756) (lf 1728595) (lf 1728595)) (lf 9445872513900345131196)) (node (node (lf 112709673787531) (lf 1144030862041055260) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416622761) (lf 1022424877082640398) (lf 12416622761) (lf 12416622761)) (node (lf 977398781112287384) (lf 936836693758705690) (lf 977398781112287384) (lf 977398781112287384)) (lf 3424565)) (node (node (lf 10256777044238889312262) (lf 1144040757645852716) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1597507) (lf 1022418282294476848) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 120958896832572) (lf 909411) (lf 909411)) (lf 3359083)) (node (node (lf 55528894341157) (lf 954865382027067450) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 720660612170072076) (lf 6107521035) (lf 6107521035)) (node (lf 2056419) (lf 1153024871048380472) (lf 2056419) (lf 2056419)) (lf 98964972896308))) (node (node (node (lf 1351813) (lf 837768490630152220) (lf 1351813) (lf 1351813)) (node (lf 7583703057) (lf 7516979290) (lf 7583703057) (lf 7583703057)) (node (lf 121510599237843) (lf 7010555462912068419604) (lf 121510599237843) (lf 121510599237843)) (lf 3383707)) (node (node (lf 3288473615) (lf 1035953265466703900) (lf 3288473615) (lf 3288473615)) (node (lf 9224227824150619963546) (lf 1022413882503069718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523571279) (lf 7010609509406131847194) (lf 8523571279) (lf 8523571279)) (lf 3473729)) (node (node (lf 12416393365) (lf 9371873829932193398836) (lf 12416393365) (lf 12416393365)) (node (lf 125907840344261) (lf 140752723574840) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 140751448309840) (lf 1859787) (lf 1859787)) (lf 3375485)) (node (node (lf 1035920284480454790) (lf 1144016568390123578) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849485) (lf 990888684440387596) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007221) (lf 140752253861950) (lf 2007221) (lf 2007221)) (lf 102263507599418))) (node (node (node (lf 1187975) (lf 126450682740764) (lf 1187975) (lf 1187975)) (node (lf 31339638464533) (lf 1144052852273938528) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 990899680093700116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195157)) (node (node (lf 1204243) (lf 918836583665713196) (lf 1204243) (lf 1204243)) (node (lf 8389107765) (lf 124805711134758) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076771388835266596) (lf 1153049058291286042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369)) (node (node (lf 33537050976269) (lf 102260621656118) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486173379) (lf 1022435875822960708) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484325) (lf 990906278237306916) (lf 16980484325) (lf 16980484325)) (lf 98965106622492)) (node (node (lf 11879653541) (lf 112157703012428) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 990906276626694156) (lf 44535523106831) (lf 44535523106831)) (lf 16443580601) (lf 1026937272199315540))) (node (node (node (lf 1006739467) (lf 1144026463994478620) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 1022420478901846028) (lf 103915996881045) (lf 103915996881045)) (node (lf 118761685827734) (lf 7674638250666331865110) (lf 118761685827734) (lf 118761685827734)) (lf 3260709)) (node (node (lf 46732801187861) (lf 113257214492716) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 1022413883442593828) (lf 8523341883) (lf 8523341883)) (node (lf 1044962122311188646) (lf 972874287273410608) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3539291)) (node (node (lf 104464343318678) (lf 139646433181750) (lf 104464343318678) (lf 104464343318678)) (node (lf 7047094345) (lf 124809335472216) (lf 7047094345) (lf 7047094345)) (node (lf 62129856913489) (lf 7969876242132420296752) (lf 62129856913489) (lf 62129856913489)) (lf 116557158711340)) (node (node (lf 33538393350181) (lf 113257214640206) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 972865489972428814) (lf 1712209) (lf 1712209)) (lf 2089211) (lf 7516930055)))) (node (node (node (node (lf 1335435) (lf 98959536521244) (lf 1335435) (lf 1335435)) (node (lf 855780697633505422) (lf 1035945568885227606) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14430150867) (lf 846764700808478740) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902529086)) (node (node (lf 112159850864772) (lf 1135024762163740700) (lf 112159850864772) (lf 112159850864772)) (node (lf 94905178124558541550665770) (lf 124805308383252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832795852) (lf 140748227035162) (lf 14832795852) (lf 14832795852)) (lf 3178809)) (node (node (lf 963853893275631750) (lf 1035926877187260468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161584323) (lf 1022431476434206768) (lf 14161584323) (lf 14161584323)) (node (lf 811051) (lf 120959031050302) (lf 811051) (lf 811051)) (lf 3408241)) (node (node (lf 125906229469349) (lf 963872581281824826) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893198019) (lf 846764700271607820) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 140752253812792) (lf 1859763) (lf 1859763)) (lf 102263507337270))) (node (node (node (lf 319495) (lf 98962489376796) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 1144039658134208602) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785941) (lf 6936804515414115024916) (lf 121510330785941) (lf 121510330785941)) (lf 3260681)) (node (node (lf 5436219409) (lf 126451354222620) (lf 5436219409) (lf 5436219409)) (node (lf 4094124085) (lf 1022431474689376278) (lf 4094124085) (lf 4094124085)) (node (lf 193520556769360) (lf 1153024869035114522) (lf 193520556769360) (lf 193520556769360)) (lf 3227973)) (node (node (lf 14564139161) (lf 9371909858729212428340) (lf 14564139161) (lf 14564139161)) (node (lf 8412670170696942895236) (lf 1022431477239513148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023323630321834) (lf 17181671584) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473789)) (node (node (lf 3825541159) (lf 927853679867445324) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 1153022669072302092) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443547861) (lf 1044956072983199812) (lf 16443547861) (lf 16443547861)) (lf 102263507779642))) (node (node (node (lf 1187973) (lf 927843783054671900) (lf 1187973) (lf 1187973)) (node (lf 93091568025196665124454420) (lf 1144040757645934694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1153035863748902932) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 10134659219) (lf 102262098051116) (lf 10134659219) (lf 10134659219)) (node (lf 33538661785629) (lf 138001327063100) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074085041039229092) (lf 936838893184614436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473749)) (node (node (lf 10805797015) (lf 1026932871938015286) (lf 10805797015) (lf 10805797015)) (node (lf 8486430125394151096454) (lf 140754334285892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8560081975002093977638) (lf 1957999) (lf 1957999)) (lf 113258757996572)) (node (node (lf 15637815465) (lf 954876377143345230) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 1044956069225103372) (lf 114912858300559) (lf 114912858300559)) (lf 17248755897) (lf 117656670388310))) (node (node (node (lf 10403029131) (lf 113256140750876) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 1022435872064864268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 1153024868766679062) (lf 53332287332425) (lf 53332287332425)) (lf 3227943)) (node (node (lf 83418980840616371656237060) (lf 1144030862041055276) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 17114325179) (lf 1022431475628900388) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498665) (lf 846777895753318456) (lf 57731273498665) (lf 57731273498665)) (lf 3490145)) (node (node (lf 10805772432) (lf 1144039658134208566) (lf 10805772432) (lf 10805772432)) (node (lf 14564270279) (lf 127558584336488) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510795824) (lf 7674737344151785357360) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 6040158215)) (node (node (lf 90671650296583557193433100) (lf 1144027563506401358) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843418185) (lf 7674638246268285353998) (lf 62127843418185) (lf 62127843418185)) (lf 14020088513050675347516) (lf 125353251864672))))) (node (node (node (node (node (lf 286731) (lf 1035953267681312868) (lf 286731) (lf 286731)) (node (lf 12819243179) (lf 1135023662652145748) (lf 12819243179) (lf 12819243179)) (node (lf 101553901283135817486237712) (lf 1153030365788028942) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141304224719037)) (node (node (lf 13624369291) (lf 1144027563506122780) (lf 13624369291) (lf 13624369291)) (node (lf 31339772698647) (lf 1022399588314824718) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 1044956069896192022) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3457325)) (node (node (lf 7822230218758660702340) (lf 125351037190188) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228325425) (lf 1022420480646676518) (lf 4228325425) (lf 4228325425)) (node (lf 15638241481) (lf 1044936279357980728) (lf 15638241481) (lf 15638241481)) (lf 3457381)) (node (node (lf 11476967587) (lf 918836584605384762) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 6493893502061884063756) (lf 14564335817) (lf 14564335817)) (node (lf 974947) (lf 8560226095687728234544) (lf 974947) (lf 974947)) (lf 138547391594540))) (node (node (node (lf 7158066364012550996100) (lf 116553870049308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176328683662) (lf 1135024762163822678) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 963886882651390098) (lf 1044923084413141012) (lf 963886882651390098) (lf 963886882651390098)) (lf 140204511707326)) (node (node (lf 9731956875) (lf 138546787336220) (lf 9731956875) (lf 9731956875)) (node (lf 105016045559963) (lf 1022424877485293588) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305359) (lf 7010555466210603302938) (lf 6510305359) (lf 6510305359)) (lf 3440955)) (node (node (lf 5972893717) (lf 7600977391653600460852) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 140754334122032) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 1044942876427747396) (lf 2056429) (lf 2056429)) (lf 3391859)) (node (node (lf 1026919682362613892) (lf 1144016568389943354) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388872717) (lf 1044923083876270092) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566517) (lf 1153030368875036732) (lf 8389566517) (lf 8389566517)) (lf 8926265398))) (node (node (node (lf 1630343) (lf 1144013269854748700) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 1144052852273938522) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 7674692292762348781588) (lf 119311307415701) (lf 119311307415701)) (lf 3244301)) (node (node (lf 10805715085) (lf 837768490630152236) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504349) (lf 1022424877887946778) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892579) (lf 990900780007997466) (lf 1892579) (lf 1892579)) (lf 3342663)) (node (node (lf 10404368996933625331722) (lf 1144013269855109172) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98531217785703672605851654) (lf 140752723607612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 8560081973902582349860) (lf 7584194605) (lf 7584194605)) (lf 3408255)) (node (node (lf 3825606697) (lf 963882476886474828) (lf 3825606697) (lf 3825606697)) (node (lf 8117504253868195217548) (lf 1153024868095590412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800631) (lf 1153049061244076102) (lf 8523800631) (lf 8523800631)) (lf 1144026464464650316))) (node (node (node (lf 1384593) (lf 102262098051100) (lf 1384593) (lf 1384593)) (node (lf 103915996995733) (lf 1022398488668962828) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 1153049057888632852) (lf 119311441748167) (lf 119311441748167)) (lf 3326231)) (node (node (lf 12013723795) (lf 112156226453548) (lf 12013723795) (lf 12013723795)) (node (lf 12685099188) (lf 124809066578008) (lf 12685099188) (lf 12685099188)) (node (lf 108203214782563847118798918) (lf 972868789715271718) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145)) (node (node (lf 12819112079) (lf 116554675683382) (lf 12819112079) (lf 12819112079)) (node (lf 5436416071) (lf 140752723689542) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 8560118009296671146032) (lf 8523735119) (lf 8523735119)) (lf 138547525812252)) (node (node (lf 1400995) (lf 963883577471844430) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 990873291411587086) (lf 131405532684431) (lf 131405532684431)) (lf 134155989614776) (lf 117656804786262)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144039658738401380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468647) (lf 1135023662652194900) (lf 16040468647) (lf 16040468647)) (node (lf 114912791199888) (lf 720658413683654676) (lf 114912791199888) (lf 114912791199888)) (lf 139104664395965)) (node (node (lf 81000833945388945089052676) (lf 1026937269984591900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772813353) (lf 1022413881966198798) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 792721505682587674) (lf 14564384921) (lf 14564384921)) (lf 3309873)) (node (node (lf 10256632912558071889926) (lf 7516979244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 175926021685296) (lf 124809335062566) (lf 175926021685296) (lf 175926021685296)) (node (lf 893027) (lf 891816091050360892) (lf 893027) (lf 893027)) (lf 3424615)) (node (node (lf 12013887651) (lf 927843785336537146) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 6051198665889813790732) (lf 6107537483) (lf 6107537483)) (node (lf 2007267) (lf 140752253747248) (lf 2007267) (lf 2007267)) (lf 98964972716084))) (node (node (node (lf 565253) (lf 7516553244) (lf 565253) (lf 565253)) (node (lf 3288702993) (lf 1144031961552912470) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623812) (lf 7231862348601457147924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3416479)) (node (node (lf 1695887) (lf 7516979228) (lf 1695887) (lf 1695887)) (node (lf 105015911276715) (lf 1022401787874983958) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523620431) (lf 6936804518712649908250) (lf 8523620431) (lf 8523620431)) (lf 3350935)) (node (node (lf 12416393367) (lf 927840485325258804) (lf 12416393367) (lf 12416393367)) (node (lf 117111747289283) (lf 1022425979412856888) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056431) (lf 1044943975939375174) (lf 2056431) (lf 2056431)) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 9371972912422530613306) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 6936768482219049484300) (lf 114912724082885) (lf 114912724082885)) (node (lf 2072821) (lf 140752253845564) (lf 2072821) (lf 2072821)) (lf 138547391594550))) (node (node (node (lf 598041) (lf 6040240156) (lf 598041) (lf 598041)) (node (lf 1482805) (lf 1144040757645852768) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 7674701299961603538964) (lf 134704470204565) (lf 134704470204565)) (lf 3260687)) (node (node (lf 14027071633) (lf 6040240172) (lf 14027071633) (lf 14027071633)) (node (lf 68723570860061) (lf 124809334964250) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 1153040262198132762) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 15944730714125) (lf 9372080995515052818484) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 1044959920871243838) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501005) (lf 7674692301558441803812) (lf 8389501005) (lf 8389501005)) (lf 8925839388)) (node (node (lf 11879653543) (lf 112157702963276) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 990899679556829196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248985305) (lf 1044956074325377112) (lf 17248985305) (lf 17248985305)) (lf 113258758275150))) (node (node (node (lf 1646761) (lf 112156629106716) (lf 1646761) (lf 1646761)) (node (lf 101716973625493) (lf 1022407284762116108) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761685926086) (lf 972865490509299734) (lf 118761685926086) (lf 118761685926086)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 1144026463994478636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16912982196) (lf 17181728928) (lf 16912982196) (lf 16912982196)) (node (lf 128108608413863) (lf 846773497706807344) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)) (node (node (lf 12819030159) (lf 1144031961552699446) (lf 12819030159) (lf 12819030159)) (node (lf 5973286981) (lf 1044959922079203408) (lf 5973286981) (lf 5973286981)) (node (lf 17114718415) (lf 1153025970023153712) (lf 17114718415) (lf 17114718415)) (lf 8925921324)) (node (node (lf 12550758539) (lf 113257214591054) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656526) (lf 792721504877281294) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1007707) (lf 125353386082394)))) (node (node (node (node (lf 1204359) (lf 139646903238768) (lf 1204359) (lf 1204359)) (node (lf 12819193999) (lf 1144030862041284692) (lf 12819193999) (lf 12819193999)) (node (lf 5839167571) (lf 738678309751390228) (lf 5839167571) (lf 5839167571)) (lf 9445872513900345000124)) (node (node (lf 79174300680324) (lf 117653784674332) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416622745) (lf 1022425976594284558) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 972865490777735194) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473717)) (node (node (lf 118207768879251) (lf 138546787516460) (lf 118207768879251) (lf 118207768879251)) (node (lf 4765294659) (lf 1022420481317765168) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 1044938478381236284) (lf 909387) (lf 909387)) (lf 3457387)) (node (node (lf 88253503491431971867082756) (lf 954865383100809274) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 990876589812301836) (lf 13893214411) (lf 13893214411)) (node (lf 2056403) (lf 990896383974686776) (lf 2056403) (lf 2056403)) (lf 1135006071070359604))) (node (node (node (lf 1613957) (lf 918833285130780700) (lf 1613957) (lf 1613957)) (node (lf 11216124826914660876304) (lf 138546787385434) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311307530437) (lf 7674638249566820237332) (lf 119311307530437) (lf 119311307530437)) (lf 3178761)) (node (node (lf 5435957263) (lf 125351842578460) (lf 5435957263) (lf 5435957263)) (node (lf 9224218816401005428890) (lf 1022420479572934678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523538511) (lf 7674692296060883664922) (lf 8523538511) (lf 8523538511)) (lf 3522881)) (node (node (lf 14563877013) (lf 9371900851529957670964) (lf 14563877013) (lf 14563877013)) (node (lf 125908377247941) (lf 1022421581634715708) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859755) (lf 120960775880792) (lf 1859755) (lf 1859755)) (lf 3391869)) (node (node (lf 1384489) (lf 9372080998813587701818) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1153018271025725452) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980549861) (lf 990900782826569796) (lf 16980549861) (lf 16980549861)) (lf 102263507648570))) (node (node (node (lf 1253511) (lf 7516635164) (lf 1253511) (lf 1253511)) (node (lf 33538661720085) (lf 1035953266137808996) (lf 33538661720085) (lf 33538661720085)) (node (lf 9002984002601856041108) (lf 990900779605344276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227925)) (node (node (lf 1543675923) (lf 927843783054671916) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 124806382223408) (lf 4094009373) (lf 4094009373)) (node (lf 130307766132933) (lf 792723705108496420) (lf 130307766132933) (lf 130307766132933)) (lf 3342673)) (node (node (lf 1279055281468424212) (lf 102261024309302) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 127008023044291) (lf 124809335308356) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 140752253648932) (lf 15906676941) (lf 15906676941)) (lf 9060139036)) (node (node (lf 12416524453) (lf 1144026463994642508) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 1153035863212032012) (lf 5436465167) (lf 5436465167)) (lf 16443449529) (lf 116557158940756))) (node (node (node (lf 1812045835) (lf 954876376337989660) (lf 1812045835) (lf 1812045835)) (node (lf 6936804533563976614036) (lf 1022424876948422668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211594469526) (lf 990888685111476246) (lf 118211594469526) (lf 118211594469526)) (lf 3309861)) (node (node (lf 83417800140907063963435012) (lf 1144027563506122796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341879) (lf 1022418281489170468) (lf 8523341879) (lf 8523341879)) (node (lf 1071983720075411622) (lf 120958091526192) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163)) (node (node (lf 104464343318670) (lf 126450683084854) (lf 104464343318670) (lf 104464343318670)) (node (lf 7047159881) (lf 1044959922616074328) (lf 7047159881) (lf 7047159881)) (node (lf 62129454063665) (lf 990899681972748336) (lf 62129454063665) (lf 62129454063665)) (lf 117656670355500)) (node (node (lf 26941055082509) (lf 1144027563506270286) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 120957017636878) (lf 53331750412365) (lf 53331750412365)) (lf 2056379) (lf 9060614234)))) (node (node (node (node (lf 1597579) (lf 3624239132) (lf 1597579) (lf 1597579)) (node (lf 1071961176731369638) (lf 117655261102166) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14295916739) (lf 855771900063236116) (lf 14295916739) (lf 14295916739)) (lf 140754603163886)) (node (node (lf 1171471) (lf 1144031961552699420) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 1022407285298987028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16913244372) (lf 6936714446720102334490) (lf 16913244372) (lf 16913244372)) (lf 3277113)) (node (node (lf 1677910037) (lf 1144013269854765108) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 1022435874480783408) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 140750240350270) (lf 614443) (lf 614443)) (lf 3441009)) (node (node (lf 810740302977712260) (lf 9371909862027747311674) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893197963) (lf 855771899526365196) (lf 13893197963) (lf 13893197963)) (node (lf 1728691) (lf 1153049060304551992) (lf 1728691) (lf 1728691)) (lf 113258623778870))) (node (node (node (lf 581639) (lf 1026919677798285340) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 126451354222682) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 7010591491709087449108) (lf 117112149942421) (lf 117112149942421)) (lf 3293449)) (node (node (lf 9731956877) (lf 1144040757645852700) (lf 9731956877) (lf 9731956877)) (node (lf 4094124077) (lf 1022435872735952918) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 7674701303260138422298) (lf 1859683) (lf 1859683)) (lf 3342661)) (node (node (lf 1269787) (lf 98962489688116) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 1022435875286089788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 140753058922600) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 7046766631) (lf 8412643151291691417676) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 7010609501709550452748) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547829) (lf 140752253911108) (lf 16443547829) (lf 16443547829)) (lf 102262098051079))) (node (node (node (lf 1253509) (lf 963872580610506780) (lf 1253509) (lf 1253509)) (node (lf 103916265447603) (lf 9372081023002843512934) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973401671) (lf 990910675210141716) (lf 5973401671) (lf 5973401671)) (lf 3211543)) (node (node (lf 10403094675) (lf 1135009369000722476) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810925) (lf 124807321747518) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003056068993060733092) (lf 120957286219812) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490133)) (node (node (lf 10805797007) (lf 113256140750902) (lf 10805797007) (lf 10805797007)) (node (lf 8486466154191170060422) (lf 1022431477910601798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 1153018272770555942) (lf 7584211047) (lf 7584211047)) (lf 9060433948)) (node (node (lf 15637881001) (lf 963883575995449422) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 140752253452300) (lf 131405666967751) (lf 131405666967751)) (lf 15638143161) (lf 117656670437462))) (node (node (node (lf 11476770955) (lf 1026933971449659420) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 124809334849548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438565960) (lf 990896381692985366) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260711)) (node (node (lf 117110136283283) (lf 117653784674348) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325179) (lf 124809335046180) (lf 17114325179) (lf 17114325179)) (node (lf 13282160193960348811304) (lf 855785095008075832) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3514795)) (node (node (lf 1335331) (lf 1144040757645852726) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 17181728988) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488242360368) (lf 990900781484392496) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 125353251864620)) (node (node (lf 90673421238059478307651620) (lf 963886874530332756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 990888684574605326) (lf 62128917192781) (lf 62128917192781)) (lf 1711436586065756220) (lf 8926396512))))) (node (node (node (node (node (lf 548875) (lf 125353251962980) (lf 548875) (lf 548875)) (node (lf 11879669903) (lf 1144030862041104468) (lf 11879669903) (lf 11879669903)) (node (lf 101553901350691461164236816) (lf 1153035863346249742) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 141304224653533)) (node (node (lf 7453250302387237781643) (lf 963886874261880860) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638307581975) (lf 1022401787338113038) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210304249880) (lf 140752253534230) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3506477)) (node (node (lf 954862087049461892) (lf 7516930092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094107697) (lf 1130506871703568422) (lf 4094107697) (lf 4094107697)) (node (lf 15638241449) (lf 140749837697080) (lf 15638241449) (lf 15638241449)) (lf 3506533)) (node (node (lf 12013838499) (lf 918836585008037946) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 990869992742436876) (lf 15638077641) (lf 15638077641)) (node (lf 974899) (lf 1153035865627951152) (lf 974899) (lf 974899)) (lf 139646903238700))) (node (node (node (lf 106501) (lf 117653515894812) (lf 106501) (lf 106501)) (node (lf 1450033) (lf 1144031961552781398) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 140748226986004) (lf 1744981) (lf 1744981)) (lf 17249067261)) (node (node (lf 13892722831) (lf 139646433181724) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 124809334915092) (lf 103916399648939) (lf 103916399648939)) (node (lf 8523620443) (lf 7674638252865355120666) (lf 8523620443) (lf 8523620443)) (lf 3473723)) (node (node (lf 5973155865) (lf 918833286473154612) (lf 5973155865) (lf 5973155865)) (node (lf 55531042086981) (lf 1022420481854636088) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 140750643003460) (lf 1941707) (lf 1941707)) (lf 3424627)) (node (node (lf 1368103) (lf 1035930175722487866) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 140748226920460) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7852564565) (lf 990906279847919676) (lf 7852564565) (lf 7852564565)) (lf 125353251864630))) (node (node (node (lf 204817) (lf 102258474139676) (lf 204817) (lf 204817)) (node (lf 12550824099) (lf 125351842578528) (lf 12550824099) (lf 12550824099)) (node (lf 134704738771093) (lf 7969840197942238478356) (lf 134704738771093) (lf 134704738771093)) (lf 3162383)) (node (node (lf 11879456909) (lf 1144013269854748716) (lf 11879456909) (lf 11879456909)) (node (lf 68723570860085) (lf 1022425977399590938) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 990906277566218266) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 12550627475) (lf 9371972909123995729972) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 140754334220348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 1153018272636338212) (lf 8389501029) (lf 8389501029)) (lf 3441023)) (node (node (lf 7046832169) (lf 963882477960216652) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 7674701295563557027852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798647) (lf 990910679236673616) (lf 7986798647) (lf 7986798647)) (lf 963883579015348302))) (node (node (node (lf 1646737) (lf 1135009369000722460) (lf 1646737) (lf 1646737)) (node (lf 99517816152213) (lf 1022399588180606988) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 990876590483390486) (lf 119311441748119) (lf 119311441748119)) (lf 3244315)) (node (node (lf 14161207443) (lf 112156629106732) (lf 14161207443) (lf 14161207443)) (node (lf 138551150198964) (lf 15235514528) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798886) (lf 120957420437542) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681)) (node (node (lf 10403111055) (lf 1144030862041055286) (lf 10403111055) (lf 10403111055)) (node (lf 5973286983) (lf 140754334302278) (lf 5973286983) (lf 5973286983)) (node (lf 17114718439) (lf 1153022671488221232) (lf 17114718439) (lf 17114718439)) (lf 139646903238684)) (node (node (lf 1532075) (lf 9298122896727891165262) (lf 1532075) (lf 1532075)) (node (lf 1071971074416656582) (lf 1153002877996924942) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 140753059381432) (lf 1144031962022789206)))) (node (node (node (node (lf 1138821) (lf 126452763590758) (lf 1138821) (lf 1138821)) (node (lf 12819243151) (lf 1144030862041153620) (lf 12819243151) (lf 12819243151)) (node (lf 114912791167120) (lf 990874391325884436) (lf 114912791167120) (lf 114912791167120)) (lf 139104127525053)) (node (node (lf 81000834017446539126980612) (lf 1035944469373550620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655833) (lf 1022418280012775438) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 828750302701617178) (lf 14564368585) (lf 14564368585)) (lf 3375413)) (node (node (lf 10256777027746147745798) (lf 139646433230892) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 175926021652528) (lf 1044959919260631078) (lf 175926021652528) (lf 175926021652528)) (node (lf 893003) (lf 936852087324147772) (lf 893003) (lf 893003)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 9371873833230728282170) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 6936642381429482881036) (lf 6107553867) (lf 6107553867)) (node (lf 2007251) (lf 1153049059767681072) (lf 2007251) (lf 2007251)) (lf 98964972765236))) (node (node (node (lf 1155205) (lf 138546786959388) (lf 1155205) (lf 1155205)) (node (lf 7583703085) (lf 9372081014206750490710) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623764) (lf 990882087907393556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3514795)) (node (node (lf 1187857) (lf 138546787385372) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 124805308399638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107619407) (lf 990893083426488346) (lf 6107619407) (lf 6107619407)) (lf 3375425)) (node (node (lf 14563877015) (lf 927840485727911988) (lf 14563877015) (lf 14563877015)) (node (lf 125907840311491) (lf 124809335210040) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 140750777221190) (lf 1958091) (lf 1958091)) (lf 3187075)) (node (node (lf 11342766243) (lf 9371981919621785370682) (lf 11342766243) (lf 11342766243)) (node (lf 114912724082829) (lf 7010555458514021908492) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 1153049060572987452) (lf 2007269) (lf 2007269)) (lf 139646903238710))) (node (node (node (lf 598057) (lf 6442893340) (lf 598057) (lf 598057)) (node (lf 33538930286629) (lf 138546787516512) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406084) (lf 990896381558767636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326223)) (node (node (lf 14027202705) (lf 6442893356) (lf 14027202705) (lf 14027202705)) (node (lf 4094074925) (lf 1044959918455324698) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280644) (lf 1044956070164627482) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178833)) (node (node (lf 33537051025429) (lf 954865381221548086) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023060679) (lf 1022425980218163268) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 1153024869706203172) (lf 8389500973) (lf 8389500973)) (lf 9060057116)) (node (node (lf 12416524455) (lf 1144026463994593356) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 990900779068473356) (lf 1695823) (lf 1695823)) (node (lf 17248985273) (lf 140752254074968) (lf 17248985273) (lf 17248985273)) (lf 1144027563976278094))) (node (node (node (lf 7379454317793767374980) (lf 1026932871938015260) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702591025317) (lf 1022413881831981068) (lf 134702591025317) (lf 134702591025317)) (node (lf 118761685926038) (lf 120957017702422) (lf 118761685926038) (lf 118761685926038)) (lf 3195173)) (node (node (lf 1220629) (lf 113255738097708) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 17181925536) (lf 1564735) (lf 1564735)) (node (lf 1071984270166999238) (lf 855780696961564720) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473755)) (node (node (lf 855771900466610318) (lf 6443188278) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047028805) (lf 140752723771472) (lf 7047028805) (lf 7047028805)) (node (lf 2089199) (lf 7305793455477668479024) (lf 2089199) (lf 2089199)) (lf 102263507337260)) (node (node (lf 26941055131685) (lf 1144027563506221134) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074416623758) (lf 846764700405825550) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1007675) (lf 7516930053)))) (node (node (node (node (lf 1335431) (lf 139647037456496) (lf 1335431) (lf 1335431)) (node (lf 16040583335) (lf 117654187360342) (lf 16040583335) (lf 16040583335)) (node (lf 6107603027) (lf 792721505279934484) (lf 6107603027) (lf 6107603027)) (lf 9335178535360133824700)) (node (node (lf 918813498284261508) (lf 117654187327516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716906541208) (lf 1022431474152505358) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053717709) (lf 120957017735194) (lf 139103053717709) (lf 139103053717709)) (lf 3506485)) (node (node (lf 14429659287) (lf 139646433361964) (lf 14429659287) (lf 14429659287)) (node (lf 13356277955) (lf 1022424879364341808) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 140750106132540) (lf 909355) (lf 909355)) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 9371900854828492554298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 792721504743063564) (lf 13758980291) (lf 13758980291)) (node (lf 2056371) (lf 990900782021263416) (lf 2056371) (lf 2056371)) (lf 1144013270325116980))) (node (node (node (lf 122887) (lf 927840484519739420) (lf 122887) (lf 122887)) (node (lf 11879645328) (lf 139646433230938) (lf 11879645328) (lf 11879645328)) (node (lf 119311307530389) (lf 990888684977258516) (lf 119311307530389) (lf 119311307530389)) (lf 3211529)) (node (node (lf 3288473613) (lf 1135032458745249820) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 1022424877619511318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145255379022) (lf 7969840201240773361690) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3547567)) (node (node (lf 12416458905) (lf 963869282344288308) (lf 12416458905) (lf 12416458905)) (node (lf 7822338331541218279556) (lf 1022424880169648188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056395) (lf 140751985180760) (lf 2056395) (lf 2056395)) (lf 3416479)) (node (node (lf 2751782949) (lf 7896134317226884448332) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 6936804511016068513804) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980549845) (lf 990906280384790596) (lf 16980549845) (lf 16980549845)) (lf 1026922978548154426))) (node (node (node (lf 1384583) (lf 138546787041308) (lf 1384583) (lf 1384583)) (node (lf 93091568025198314593337380) (lf 9371981942711529554020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 1153030366190682132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077)) (node (node (lf 1812111379) (lf 102260621656108) (lf 1812111379) (lf 1812111379)) (node (lf 8389107757) (lf 124806919094328) (lf 8389107757) (lf 8389107757)) (node (lf 128108474179749) (lf 828752502127525924) (lf 128108474179749) (lf 128108474179749)) (lf 3375445)) (node (node (lf 1279055281468424204) (lf 1144016568389681206) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 127008023109831) (lf 1044959921273897028) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484301) (lf 1153049058962374692) (lf 16980484301) (lf 16980484301)) (lf 102263507337244)) (node (node (lf 15637749925) (lf 9371972922318135263308) (lf 15637749925) (lf 15637749925)) (node (lf 5302181903) (lf 990910674673270796) (lf 5302181903) (lf 5302181903)) (lf 17248887001) (lf 1135023663256404052))) (node (node (node (lf 1812062219) (lf 963883575726948380) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759972) (lf 1022425976460066828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1153018271696814102) (lf 1777753) (lf 1777753)) (lf 3326245)) (node (node (lf 83418980732527781374738436) (lf 116554273030188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705591) (lf 1022420480512458788) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 1044931881311469616) (lf 1908841) (lf 1908841)) (lf 3342687)) (node (node (lf 104464343285902) (lf 7516979254) (lf 104464343285902) (lf 104464343285902)) (node (lf 13490512069) (lf 140752723837016) (lf 13490512069) (lf 13490512069)) (node (lf 13577312605488510992464) (lf 8560172052492199690288) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 6040158213)) (node (node (lf 33538393350157) (lf 9371981930616901648462) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 140748226936846) (lf 62127843434573) (lf 62127843434573)) (lf 2072701) (lf 139646903238746)))) (node (node (node (node (lf 1335443) (lf 102258474057756) (lf 1335443) (lf 1335443)) (node (lf 1071953479747289230) (lf 1144031961552732246) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14295916691) (lf 936836693356052500) (lf 14295916691) (lf 14295916691)) (lf 1153061709118554302)) (node (node (lf 1215980696489771014) (lf 6443188252) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 94905178124558541550600218) (lf 1022413882368851988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913244364) (lf 990882088310046746) (lf 16913244364) (lf 16913244364)) (lf 3309881)) (node (node (lf 3825410071) (lf 7600896326860307644468) (lf 3825410071) (lf 3825410071)) (node (lf 14161600707) (lf 124809335144496) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 891820489096872004) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457393)) (node (node (lf 1026913085091496068) (lf 102261024571450) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 927853687049044106) (lf 936836692819181580) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1126034062429536434) (lf 990896384243122236) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 116557158711350))) (node (node (node (lf 1171591) (lf 1035926877187244060) (lf 1171591) (lf 1171591)) (node (lf 3959873587) (lf 1144040757645852762) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 990893083023835156) (lf 121510599237829) (lf 121510599237829)) (lf 3326217)) (node (node (lf 10805715087) (lf 138546787516444) (lf 10805715087) (lf 10805715087)) (node (lf 4094124061) (lf 124809334931478) (lf 4094124061) (lf 4094124061)) (node (lf 827491) (lf 990896381961420826) (lf 827491) (lf 827491)) (lf 3211591)) (node (node (lf 32437539397651) (lf 98963563429940) (lf 32437539397651) (lf 32437539397651)) (node (lf 8412670172896167501956) (lf 1130522266342981692) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584194661) (lf 6789194542823244169252) (lf 7584194661) (lf 7584194661)) (lf 3539325)) (node (node (lf 3288670245) (lf 8486430127586663841868) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 7674692288364302270476) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443416757) (lf 1153049061109858372) (lf 16443416757) (lf 16443416757)) (lf 1135009369605242938))) (node (node (node (lf 1384581) (lf 102260621656092) (lf 1384581) (lf 1384581)) (node (lf 101716973740197) (lf 1144052852273938544) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401623) (lf 1153040261795479572) (lf 5973401623) (lf 5973401623)) (lf 3227927)) (node (node (lf 12013707411) (lf 1144016568389681196) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810909) (lf 124807724400708) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074083391570215076) (lf 140748495519780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178841)) (node (node (lf 12819112091) (lf 113257214492726) (lf 12819112091) (lf 12819112091)) (node (lf 8486466157489704943750) (lf 1022435875957178438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523751535) (lf 8560118003799113007142) (lf 8523751535) (lf 8523751535)) (lf 6442680327)) (node (node (lf 1400875) (lf 963883576398102606) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 1153049057351761932) (lf 114912858267791) (lf 114912858267791)) (lf 140753864818904) (lf 117656804655190))) (node (node (node (lf 13624254603) (lf 1035941170838618140) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 1044959917515800588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103971162662587912732344344) (lf 990900779739562006) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309863)) (node (node (lf 117110136316053) (lf 117654187327532) (lf 117110136316053) (lf 117110136316053)) (node (lf 2089151) (lf 1044959919126413348) (lf 2089151) (lf 2089151)) (node (lf 15638257893) (lf 936849888300892216) (lf 15638257893) (lf 15638257893)) (lf 3375461)) (node (node (lf 2617548835) (lf 139646433361974) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 17181925596) (lf 14027399365) (lf 14027399365)) (node (lf 13577312604388730732592) (lf 8560181059691454447664) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 126452763508780)) (node (node (lf 90673421238059478307651596) (lf 963886874932985940) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 1153018271159943182) (lf 62128917192777) (lf 62128917192777)) (lf 1711436586065690684) (lf 9060614240))))) (node (node (node (node (node (lf 286739) (lf 1135032459349426276) (lf 286739) (lf 286739)) (node (lf 12819243175) (lf 1035944469373648980) (lf 12819243175) (lf 12819243175)) (node (lf 114912858316945) (lf 140752253468686) (lf 114912858316945) (lf 114912858316945)) (lf 141304224653501)) (node (node (lf 1155085) (lf 116554273030172) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 124805308334094) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 1153049058022850582) (lf 14564384981) (lf 14564384981)) (lf 3178801)) (node (node (lf 954862087250813060) (lf 139646433181740) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1441185969646010416) (lf 1022424878693253158) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1049465172316979368) (lf 855787294031331388) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539301)) (node (node (lf 11476983971) (lf 918836586081779770) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 1152999579327774732) (lf 15638143177) (lf 15638143177)) (node (lf 811059) (lf 990910677089189936) (lf 811059) (lf 811059)) (lf 139647037456428))) (node (node (node (lf 172037) (lf 6040158236) (lf 172037) (lf 172037)) (node (lf 3288703017) (lf 8486529212276024311894) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 6789140490831622602772) (lf 46734814781461) (lf 46734814781461)) (lf 17249059068)) (node (node (lf 1171595) (lf 125351037239324) (lf 1171595) (lf 1171595)) (node (lf 103916399648923) (lf 1044959918052671508) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510272591) (lf 990888685379911706) (lf 6510272591) (lf 6510272591)) (lf 3506491)) (node (node (lf 10268893333) (lf 918833287546896436) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 1130506872911527992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 936857584882286662) (lf 1941675) (lf 1941675)) (lf 3539315)) (node (node (lf 10846928731713944436742) (lf 102262098362426) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12249124497688531386380) (lf 6936714439023520940044) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852564533) (lf 1153035866433257532) (lf 7852564533) (lf 7852564533)) (lf 126452763508790))) (node (node (node (lf 335889) (lf 113254932594716) (lf 335889) (lf 335889)) (node (lf 12550824083) (lf 1144039658134208608) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 990895282047123476) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 14026940557) (lf 112155286749228) (lf 14026940557) (lf 14026940557)) (node (lf 33539064438813) (lf 1022431474957811738) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859747) (lf 1153035864151556122) (lf 1859747) (lf 1859747)) (lf 3391821)) (node (node (lf 12550627467) (lf 9371981916323250487348) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848774) (lf 1022424880303865918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693645) (lf 7231952429390097743908) (lf 7315693645) (lf 7315693645)) (lf 3473791)) (node (node (lf 7046897705) (lf 9371909871923351961676) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 990896381021896716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986667575) (lf 140752254009424) (lf 7986667575) (lf 7986667575)) (lf 113258758094926))) (node (node (node (lf 1384601) (lf 1144016568389681180) (lf 1384601) (lf 1384601)) (node (lf 103916265447589) (lf 1022401787203895308) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 828750302433181718) (lf 119311441649815) (lf 119311441649815)) (lf 3277083)) (node (node (lf 12013756563) (lf 112157702848556) (lf 12013756563) (lf 12013756563)) (node (lf 16912982202) (lf 16846127264) (lf 16912982202) (lf 16912982202)) (node (lf 108203214782563297027211302) (lf 140748629737510) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359067)) (node (node (lf 12819062935) (lf 117653784674358) (lf 12819062935) (lf 12819062935)) (node (lf 7047028807) (lf 1022435876628267088) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 990895283926171696) (lf 16040911055) (lf 16040911055)) (lf 139647037456412)) (node (node (lf 1400971) (lf 9371909873022863589454) (lf 1400971) (lf 1400971)) (node (lf 936862535504150670) (lf 6493947546356924235790) (lf 936862535504150670) (lf 936862535504150670)) (lf 1024123) (lf 8926265434)))) (node (node (node (node (lf 1204357) (lf 1144040758115811430) (lf 1204357) (lf 1204357)) (node (lf 16040583345) (lf 9371972926716181774420) (lf 16040583345) (lf 16040583345)) (node (lf 114912656949392) (lf 720660612706942996) (lf 114912656949392) (lf 114912656949392)) (lf 9445872513900345131228)) (node (node (lf 81000834017453136398098436) (lf 116555749425180) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11511025036863824265240) (lf 1022421578547707918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368537) (lf 846764701211131930) (lf 14564368537) (lf 14564368537)) (lf 3391797)) (node (node (lf 84023517546404981246148614) (lf 1144039658134208556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 175925887434800) (lf 140752723427366) (lf 175925887434800) (lf 175925887434800)) (node (lf 892971) (lf 972880884343177276) (lf 892971) (lf 892971)) (lf 3309929)) (node (node (lf 1351717) (lf 954865381624414266) (lf 1351717) (lf 1351717)) (node (lf 6107521091) (lf 990874390789013516) (lf 6107521091) (lf 6107521091)) (node (lf 2007219) (lf 990895284463042616) (lf 2007219) (lf 2007219)) (lf 1026919680013271092))) (node (node (node (lf 1220741) (lf 139646432804892) (lf 1220741) (lf 1220741)) (node (lf 7583703081) (lf 125351037239386) (lf 7583703081) (lf 7583703081)) (node (lf 12544308434414017740820) (lf 6936768486617095995412) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3547567)) (node (node (lf 1140973581) (lf 139646433230876) (lf 1140973581) (lf 1140973581)) (node (lf 9224227824150620029082) (lf 1022408384944848918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523571287) (lf 1153022670011826202) (lf 8523571287) (lf 8523571287)) (lf 3408193)) (node (node (lf 10805780629) (lf 927840486801653812) (lf 10805780629) (lf 10805780629)) (node (lf 117111747322053) (lf 1044959920468590648) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958059) (lf 120960239009872) (lf 1958059) (lf 1958059)) (lf 3219847)) (node (node (lf 15503515811) (lf 1135009369001164858) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849541) (lf 7674638245168773726220) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007253) (lf 990906279982137406) (lf 2007253) (lf 2007253)) (lf 954865384510095418))) (node (node (node (lf 79791760605869320014184452) (lf 125351036895260) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538930286613) (lf 139646433362016) (lf 33538930286613) (lf 33538930286613)) (node (lf 8117540287063797563540) (lf 1153025968144105492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178773)) (node (node (lf 7674638256168252850316) (lf 139646432886828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074909) (lf 124805576917028) (lf 4094074909) (lf 4094074909)) (node (lf 107598678076773038304280612) (lf 140752253567002) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211601)) (node (node (lf 33537051025421) (lf 963872580610506806) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393151171) (lf 1022431477776384068) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315497005) (lf 990896382632509476) (lf 7315497005) (lf 7315497005)) (lf 98964972404764)) (node (node (lf 15637749927) (lf 1026932871938179148) (lf 15637749927) (lf 15637749927)) (node (lf 5436465223) (lf 1153030365653811212) (lf 5436465223) (lf 5436465223)) (node (lf 16443580633) (lf 140753059414120) (lf 16443580633) (lf 16443580633)) (lf 116557293027412))) (node (node (node (lf 1138699) (lf 112157702848540) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 1022418279878557708) (lf 134702591025301) (lf 134702591025301)) (node (lf 972895731106496662) (lf 140748227002390) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227941)) (node (node (lf 46731190542357) (lf 113256140750892) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 1022408385884373028) (lf 4228341815) (lf 4228341815)) (node (lf 1071984270166999206) (lf 936845490254381104) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490139)) (node (node (lf 87971266216078) (lf 7516930102) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973352521) (lf 140754334384208) (lf 5973352521) (lf 5973352521)) (node (lf 1958095) (lf 7674728336952530599984) (lf 1958095) (lf 1958095)) (lf 116553870049285)) (node (node (lf 33538124898341) (lf 1026933971449806926) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071970524325265550) (lf 936836692953399310) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2072827) (lf 8926396506)))) (node (node (node (node (lf 1204363) (lf 1144052852743716988) (lf 1204363) (lf 1204363)) (node (lf 16040583311) (lf 1026938369496268886) (lf 16040583311) (lf 16040583311)) (node (lf 6107619411) (lf 828750302298963988) (lf 6107619411) (lf 6107619411)) (lf 2089087)) (node (node (lf 112159649513604) (lf 117655261069340) (lf 112159649513604) (lf 112159649513604)) (node (lf 1531963) (lf 140752723230734) (lf 1531963) (lf 1531963)) (node (lf 138553297895628) (lf 1044923084815794202) (lf 138553297895628) (lf 138553297895628)) (lf 3522869)) (node (node (lf 14429642899) (lf 1144052852273938476) (lf 14429642899) (lf 14429642899)) (node (lf 13624713411) (lf 1022425978875985968) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 936853186835775550) (lf 811083) (lf 811083)) (lf 3375473)) (node (node (lf 125906229436579) (lf 963872580879171642) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980235) (lf 828750301762093068) (lf 13758980235) (lf 13758980235)) (node (lf 1859795) (lf 1044956072177893432) (lf 1859795) (lf 1859795)) (lf 1144013270459334708))) (node (node (node (lf 188423) (lf 954862082686615580) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 125351842578522) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 1153018271562596372) (lf 121510330785989) (lf 121510330785989)) (lf 3227913)) (node (node (lf 5435957261) (lf 1144039658134208540) (lf 5435957261) (lf 5435957261)) (node (lf 1548349) (lf 1022425977131155478) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 990895282449776666) (lf 6510288977) (lf 6510288977)) (lf 3195205)) (node (node (lf 14563942553) (lf 963869282746941492) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 1130511271226540092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 127558114082920) (lf 1663147) (lf 1663147)) (lf 3441021)) (node (node (lf 3288670247) (lf 927853679464792140) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 990893082486964236) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549813) (lf 1153035866970128452) (lf 16980549813) (lf 16980549813)) (lf 102262098051077))) (node (node (node (lf 1646727) (lf 139646432886812) (lf 1646727) (lf 1646727)) (node (lf 93091568025198314593337364) (lf 1144039658134306916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 990906277163565076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293461)) (node (node (lf 1812127763) (lf 102261024309292) (lf 1812127763) (lf 1812127763)) (node (lf 8389107741) (lf 124807187529788) (lf 8389107741) (lf 8389107741)) (node (lf 9003074085041039229124) (lf 846766900637040676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424597)) (node (node (lf 10478020865789331144716) (lf 112156629106742) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7896134315035445444742) (lf 140752723673156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138554371768524) (lf 6789194543922755797030) (lf 138554371768524) (lf 138554371768524)) (lf 102263641554972)) (node (node (lf 12416589993) (lf 1144026463994773580) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300615) (lf 1153040261258608652) (lf 114912858300615) (lf 114912858300615)) (lf 17248886969) (lf 1144030862511161428))) (node (node (node (lf 9597722763) (lf 113255738097692) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 1022431474018287628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 990893083158052886) (lf 53332287348821) (lf 53332287348821)) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 116554675683372) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564859) (lf 1022424878559035428) (lf 1564859) (lf 1564859)) (node (lf 62129454243941) (lf 140749300826160) (lf 62129454243941) (lf 62129454243941)) (lf 3440993)) (node (node (lf 104463940632718) (lf 139646433230902) (lf 104463940632718) (lf 104463940632718)) (node (lf 14027399367) (lf 140754334449752) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992432) (lf 1153029268558086192) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8926216236)) (node (node (lf 33538124849165) (lf 1135020364117442638) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 7305658328797149446158) (lf 62128917192783) (lf 62128917192783)) (lf 1711436586065756268) (lf 139646433181703)))) (node (node (node (node (lf 1597587) (lf 112155286667292) (lf 1597587) (lf 1597587)) (node (lf 1071961176731369614) (lf 1026938369496318038) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14430134467) (lf 972865490375082004) (lf 14430134467) (lf 14430134467)) (lf 140754603163838)) (node (node (lf 9961593089371192508422) (lf 125351037190172) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 94905178115550791936065562) (lf 1022418280415428628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553297895628) (lf 990883187821690906) (lf 138553297895628) (lf 138553297895628)) (lf 3359035)) (node (node (lf 5972893719) (lf 837768492777685044) (lf 5972893719) (lf 5972893719)) (node (lf 14161633475) (lf 1044959919931719728) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 972885282389688388) (lf 1958125) (lf 1958125)) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 1035930175722438714) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 972865489838211084) (lf 1679437) (lf 1679437)) (node (lf 8389566565) (lf 1153025970828460092) (lf 8389566565) (lf 8389566565)) (lf 117656670355510))) (node (node (node (lf 1237127) (lf 98963563118620) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 138546787516506) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237781) (lf 1153022669609173012) (lf 121510599237781) (lf 121510599237781)) (lf 3178765)) (node (node (lf 11879456911) (lf 139646433361948) (lf 11879456911) (lf 11879456911)) (node (lf 8389107771) (lf 124805308432410) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 1153025968546758682) (lf 843875) (lf 843875)) (lf 3227975)) (node (node (lf 50029725442067) (lf 1144013269855060020) (lf 50029725442067) (lf 50029725442067)) (node (lf 1630279) (lf 124809335242812) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 6936768495413189017636) (lf 8389533805) (lf 8389533805)) (lf 3359103)) (node (node (lf 3825541157) (lf 9371873843126332932172) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629901) (lf 7969840193544191967244) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523800679) (lf 1153035867104346182) (lf 8523800679) (lf 8523800679)) (lf 1144016568860000314))) (node (node (node (lf 1646725) (lf 102261024309276) (lf 1646725) (lf 1646725)) (node (lf 101716973740181) (lf 127558583541864) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1044956069761974292) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 14161191059) (lf 927853678659469356) (lf 14161191059) (lf 14161191059)) (node (lf 68723570745373) (lf 124807858618438) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 846768000148668454) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 10805764239) (lf 1144027563506122806) (lf 10805764239) (lf 10805764239)) (node (lf 1646665) (lf 124809335324742) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 1153024869840420902) (lf 7584211023) (lf 7584211023)) (lf 9060483100)) (node (node (lf 3959791659) (lf 8412679181188222074958) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967695) (lf 6493920524759159963662) (lf 131405666967695) (lf 131405666967695)) (lf 140753864818872) (lf 1026938371710943318))) (node (node (node (lf 10403045515) (lf 113257214492700) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 140752723214348) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438565912) (lf 990906277297782806) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326247)) (node (node (lf 810731505810817156) (lf 1144031961552699436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228358201) (lf 140752723410980) (lf 4228358201) (lf 4228358201)) (node (lf 15638257865) (lf 972878685319921720) (lf 15638257865) (lf 15638257865)) (lf 3391845)) (node (node (lf 2885984291) (lf 1144052852273938486) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 140753059471464) (lf 14564270277) (lf 14564270277)) (node (lf 974965) (lf 1153030368069730352) (lf 974965) (lf 974965)) (lf 8926396460)) (node (node (lf 90673421238057828838834188) (lf 116554675732564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192721) (lf 990893082621181966) (lf 62128917192721) (lf 62128917192721)) (lf 14020088513050675347516) (lf 139646903238752))))))
set_option maxRecDepth 524288 in
private def p26012 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd621abc04306ad187e2f8861e8c4317c4310461b8be2186a311c5f10c450676018819c9bbb01046ee42b58be60ad2309c5ef0c25025e0168096812b00b404a418d898e0632190c4c5064104160178104820300bc08040ff805e03fa279c4c309e537ee0178dfa823300fc08c4099805a0262081c02f0205041e017810689b3130426c44db8982136a278c4c309e113be26184ee89db130c276419b8062066a0d1c0310345067e018819e834300c40d0433780660cda19ac03306690cee019833a867300cc19c433d80660cf2156c5f305590abe2f982ae856317cc15842b38be60aca6f3c5e71bcd137626084dc8c2b17bc30a46118bde1842307c5ef0c1d376e0198e1a975300cc6ed41f583ea07c45d4431d86b6131418e859c9ddf16740758ee89ddb14cc0f581e90b3a3bae20f842100453ba62998531010a3932773c56109c90f5e1eb831b06b13b962c585dc9dc700f4020821c9dc315240c881fa9daf3b5c76fc04308e13b762368edb8b1a178276cc5af090e178274cc01b07363a6276bc47108da0c741ac4ed58832114a769c39b1da302a40424ecf826e05e2766c12d02561782765c5dd0bbe04e414a4cc18b5e10dc2ce4c51891611c25e5cc511982052c5e5469f8b5e12342ee45ff8bce17fa30cc5e70c3118c6318869e9d93167c2a285f98bce17e23ccc2f305e21e62341c71f0d053b1e179876a9d8b353462482511b213b0e0a58abe9d8300bc01885b11be53afe6458c1502962e522fdc5e70bf53af6612814b174938ce6128ba50296326230cc5f91c66186275dcb990296323a2ffc5ff0d3d3ae6231859c8e07069410d46938e061c7c3494eb783be0aec7354dfd9bfa162275ac19115e92c360da8b0c9d433a840274eb3840a083415a4eb188161ab2757c48708d53ab638f8702813f00d404f44e38ac2138a31bc7290c6e013a73ece7d009d3a260278e8903251c06380872b0e6d3aae095806c9d53119c0ba4ea79d263a442f04ea58dba196639686589d2304d474847238e6a1c8c2c44ea388be1f12328c72f0ca13a8632086349d3f034c0864a158be2285474ece9d0942128c25289e69d3b3a744f984ad14493a7625784b113b928562f88e9d146a27a64f484b314293a762f889db13db287425389ec93b712a425589da9d372944519ca33095e288a74cc35b07dd3a5e2df85c512fd3a562d387258e561c942c4468f8e6a1a3a370c7290dc1191639686448d9f1b3c320c72f0c813a4e09b8e91819201b2747c3830bb93a36065806c9d171904397865a942f129450b47eb8fd61fa40364e898cda18d2743c1351d0b032c0bc4485890a18e602786390dc539f673e86369d070324740c13502f139fe3708e7d8e521b4273dc03d044519be394866e9cf32024405806c9cef03040364dd99bb20c1a73ac13900d939ce243849a88af06f40c9444f889e163422b4e718a9a0b542fe4e6f848e0914729461d8be215b430e46a98d521ad43784e378d6a1aa2386c71f0e191cfe2f682f51c6d186639f869f0b0b17a430c8585053139b620587309cd717b41778e369cd30334207806b0469390e2a18e429ccf0e4c1e04733870201b2389c639009d1a76379869c8c6318c4340451d8e261472315c62b0e6539960f285389cc702ac1f54e618be60be42b686228dcf1d0437346f986161ccc39a86ae8c5b18b437c441d883610740114e5f8be60bec3114e5d8a9639620d6c1ad0445396e1cd8399004539662f485f71c72395e2f485bf0ac21862273c4bf09cd3956261856706aa13ca30ec2f90c391c4631887110a391bbe31686ee8dd31cd43744e53872e0e54011431f81060c7c07480229ca308b42bb4e4f8e161d12726c4c5098e008a364c71f0d91392e39987350e3139266eb87169c8f1574722c5e90c31390e11685789c83154c29c4e3f898216cc2a884d89c7b02ac0f282f7043d38ee0f2821e9c7338cc39f470b8e561c2a71bc23d053138d63738e338e821cc2718c569036138be2b48e028c731c5431c427d862a0d62139c2730b1e09f2716c0c902f138ae06f80dd0b3938a611f82ac9c4f00bc2d785b1020d340e2cd846a99eb340c67481c719e9340e0e181c51a053896017813100d9388e275837b1c2138860c0819c9c3f16c413b4e1d80860c6c1c983569c37130426283369a57154c2834d2395be0d8c5704d1d9a3a34ac1b08d229a3b0d9c1b68d1c9c330e4c29c4e118082384270bc041039a01b270ac0db01fd384e06d813101fd38460d8802106b5383e021837b00d9383669d85731a61382e14a8e098b6209ea703c2670529381606d826b01fd024e01680928cdb1cbc3364e03839201040c081b08bff18c439885fe9c0317bc2a885b30c2137fe1c2806c9bfb1c9439586a29bf703640824df580c2124251dcdf5147537e62b783ee88171d0434f4409881201942054df7869e008a6f1c54f1bc537d62528a589bc312f42d385491bc137ce11f827a9be305c4106816e89af130426b46b38cba1ca4324462f8c5e1aca6f7c37f0bb937b62fe850f053137ae19680229bd3130419984dc9bcf168c2a682db0bf137963a186a18e6a1a826f1c08903fd37860c884d08d9b191439686cc9bbf17cc0f282ac9bbb09140d84ddb862a0dd42d685af067137663568dd78e821cfa6eac5b50c29374e16980891731374603080670469) (q (ReplayFast.packedGroup 6 0x38747cb50158232404e07280e30b3940461a0900f8d861932806c43f0cfd402e214900981a603da803c51f0a5a0f121e5c4f30a0d0f0e1e58525078540161df83b10a71400e12281e9056519fe0978100835313840d4434789c206a41a386c30cfd386619c83350aa63862269c4d3076a0cda1f1c4e907c60d62800c5270a6e0f1a7ffc01d003205227fec385081d3fee2dd84dc9a570dec2758d2b1c320d621f6c6c30cc50f9e1f383ec8d1718d434582329ff30e141c1806b00d20a542d885dc9fef03342074ff5818e1032003c10b000e069a7f9c16307d53fc603281789fdf147c29683c69fdb12dc6c24feb80d205e27f4c1350df53f9e20586ad06113f96035806308193f8e2c685dc9fc313dc1944fdf81863b3a7eec43f1fb73e7408085b11c553f6637986b087770eb41dd85389faf12442d7859c888310cc220859c9fab135419c4fd381ce16727e8c0d301e93f3e0c2819e9f9b099407f4fcb88ce04627e4c5ad09b13f1e22c84909f8b036c0804fc381aa052c07a4fc180f202520d5c28302fa06aa7dfc071013e022c32086469f7b0c542394fbb887e04022c2cdd7081616127dcc6af0d5a1a846eb85848b0f17b42c1851d0d4a1d1c2c245838b06161c7dbce451f6b379414c4df79dd63e9423581171bed3ece0e9819c9f6308e47d7c28904a91cce0198732945f12a42578a2e9f5b14247224fab816233ba7d4c075013d3e9e0598bea9ae30dbc1b48d709f4b3bac2364f238b463c8a727c5bf1cae393c2714fa38b3611b27d0c0eb00451cb61ba872c9f3f05f40c94a1f85720b34167881c942f28a450b8a1e9f3b04cc083441388ee03c4209842c8e831d0410f4f9b818602627ccc6510cb53e5e2b385389f2b16a47c9c289047203c412b4f9184723d724e2c3f313893e3e14383089f1b07043894efd85be168477e4f718a8e3dc27c5c2bd05a623627c4c7130dc612027c3ceed05593e162d586109f07189430e46cf8d9e02322a5c54b0bf93e064c583f3130d3dfe2de859c9efb018408044ed8ace0d542764f7b81e222fa7bcc1910b4e133a7bbc5a10bf53dd62db86109ee716ac2f04f71864a1342493c92707e624ba7b7c23f1dda38a27b6c2a70b393dae16b8d149ed33bb41594f318726159c7984f678aa63d962dd84d69ec701dc0114f178b463c5a7b0c54d05be07ea7afc23f05653d7625f85c50e493d6e0f582b09eb30b742d185fa9eaf18ec3984f558c6e19227a9c23d05353d4606183c49e9f1a5c2c44f4d8a3e18827a5c065066d3d2616b85fc9e8f01842074f458ca218ca7a1c55306713d0611d829e9e7f15bc29c4f3d847e167273ece7d08053cee3a1862b0bed3ce62a2859f0bed3cde0f48f3583d61072799c07b01253cc61aa83e49d3313f474c4f2f86320cd22b2c5650c353cb62a682d50bf13cae00c82489e5313f47934e399c7217e2793c56909d93c960c2819a9e4703c416e842f0bf23c8636d873a9e3f0c541ab46d9864a10ac1d286c90db13c7620c844c8147079c051821e9e3713fc2764f199c56097c07f4f1785ba17e278ac3270d76013a789c5510b66183a788c37906f61772198c5530662135a787c1e504453bde2a88ef69e1b1774785c1db0a0d3c260eb82949e0f18d4782c67d034d3c0e10f822103c606c2780c13101fd3a662a98e989dff38ac07f47358a8e1cd271ace350bf13bf62a685f89df719643144ef98b72135a77bc5b309ad3bd62aa860e9de715b430d4ee788561b6c3824eb38932183a74fc5530b723a6619984d69d2315543084e718aaa12543074e07892a0ce2702c5ab0bbd37b60ec85068e8302f40364735864a1332397c56b0c350f9e29683e68e5b0c541ad472b8bce37b2394c0111d311c9e25f8ee68e4317cc759471f806e3a7a271c4bf09c51c760eb8e9088af00a422b47158bce39c2387c12b052906b60f181ac8dff04c470246fb83a6381a37ac0c504690a762f6829c899b12f426640f3804e03ca0cac0290329064e0148192865300ac194432780560c9a046c0250119022e012808a811f0094047410f806e043a086c0370219044601b8110821700dc08540f7804e03da04ec0350139028601a80a0835300e40d441ab807206aa0d3c039034d03e601380f881eb009c07a434380760d0a1a2c03b06890d0601d8340868f00ec1a344e5897e1392363c7350d8d1b0639a86fe8c771d0431d400b8e2a002a33dc7150cf519c638a86708c971c5432546bf8e2a1b0235cc7290d7119e639486788cbb1ca432e46538e52194a35ac7290d7d1a5e35a86968cd71ad433546db8df61b6a365c6fb0d9519a637d86688a3b1c7c28e46f38e3e1c72348c72b0d211b5e39586d68d571aac37a46bb8d561aea372c6ab0dc91b4e35586d28d871aac36146b78de61c3a345c6f30d1519f6379867c8ce71bcc33946778e5e1ada31ec72d0ced162639385888c771c842c4404f8c7a013a31ac63b009d18ce31a804e8c5318cc027400b8c52002a14cc5ed05310a6e2f6829a853f17b414f45f78bce17da2fec5e70bf9124e2f58492899f12f426744d1897a13421ebc04307ad38c60208e309de303140494dd58bde375213ec04304f938f62b78e3c9c5317cc7144e2183923882709c02f1c25388e0e78e229c2b00bc70a4e1b80f2024a0d8c04103610d6e021835a86bb010c1ae43598086) (ReplayFast.packedGroup 6 0xd628a9c3d30141454629283eaa29f071c8a6c1250c6d444e8898100a297031470d46cd8d9a10028a4c52f0a6e0fba07cc25101f1451e030840c9f83031c1dc8fc0801f04cc0078100a28b032c7674dff83b237fa8a1c083010214e28a0c0cb081d44fe041839ca27b13a41ed8358a23b031c88e513b8482008a746c1291d193cf62f98f3ca27309041218e5a9c97392c2bc4f579e2e08e47ab422186ee0d6210cc2210a5e086225fc4bf0ab61c4289bc5ab0c2541b62a8906ca26b38a42db85270c2944ce3a186a11ea53d0e7a183c6975339345d483150b3a09140115131898a130419c512f8186386a896c1911a7d42c606990b0a1e30da418983cf21e13f4608d8fd0a19b0a3c866810aa2570d5c871835a811701c40454de98aa637a283ac06720e9022e057808aa253154c26c50ff862643fa893c17d034d449601583690e25003e009800f02660e0c036512386f201b286dc07521b544862e98e2a8dc71c4c3718482a23f04d414a511d876e025285ac0c72169440e324809e9fa70f4c04f4ea1829601cc05b8ea1220503a60748fd2a2370e1c88a511987ba103288bc24b01ed445609b86cea227005c049511189d606c2880c14b2201443e1c08338a21b0dec1ad510b877a0252884c0c30125441e18a8375066944161bf8490a20702dc1d1808aa20301cc04550ff86c60d0287ec1db00d9433634e8660a163046c86690b0a1f714941f750f9815e0e8c1e98fbea1ef01c4057809ea1eb038408c50f380ee02ec04a50f188c20d02877c0d9023118862b58620a1db036c7dd4249801e004c0364011830a0922006c00d002201b2713ce27020143ae715810084db09b412e859ca1d30184031825b0529439e18b8336a1cb03fc713ce271c553c5601d83131e29438e2b384eea1c309a4709407b80f601f429c50df89aa0cda7eac3811fa943760e4905ca1b70f4404f50c3804e430a86cc0bb01251b3e01680c300d9100e1b480b3074601c4367840287b30f641ef8538a1af0e0c20750d586c20c4c1a083270cee1af2869c56b0c45161617881df0b0908462e182f3051237647224205840a084429c50d188be0432079c0d504a203ca100c1f3011907e60fc850f04013c160be8f049f1b00a408f803706e63e327ddc1331f7537d60328df4a19f106424385af08a543367cc80f49bff03346ff50cb80ea027283dc07f1c992a7e856907a95372a6c5798b2504a62a7a864c57315c1222e2cb858b064610a4229888aa18f10fc85e50c5823642c6069810a961b42c45aa836916d52bbe5778b0d15f9430e389865501e943060348ff0a17f05e456a4e079c0e0cda85ec12701b2040285dc12f02f12a6e85d8aa1049a2a6a85dc24f04a22bd285cc12f018605e285bcad515ae0c1456950b587720252577c1c103762bba859c02b00522bda858c37106da2d3a744c17d1d1142be22383bd067542b600880510129422e135908a951300e401a8a88a1572b8c25b8ae0a153197c08650a796d215cc58e429b825e041a0a9c29b02a619a435350a5821a3a9423e50a381b60412850c58b0bbd419e0939066a1171304263908aa13f132c56e509d8256426e2cb846ca13302941f550978986131c0d85095853e146c249419f8982131c0ea819e96eb2d5c2148b74a1272b742148ae29bb7130426283391ce2376a848c4c1098a10f419c46b78d6e18d23a7c74f0ea201b2847c3b306fa0cda846c28315592236098810691171304261888f111a13dc4454837a10620da508c37d018e0edc2074a0f8982130c5078a1309ee284283fd0790bc53c46178907e9d1f2bcc2658b288fbb162c1c28e8e8f93162c78844b38a5214c42cb803f007a010c23983ef0fba12cc3e4508b83a6067a844c3b9210f031c20749e98c2e3a744f450858982130c785508395aa2b3c1288a98a10313042618506a0ff0bcc4a9507d83b60a5283dc0791c9941e626084c320ef01a40338506a0eb018c0bc5073887e3e72838c60915d541be066840ca0db16cc30a4eb185de3adc758830a933312bc2528998932f265c254899c8c7318e423e506b8a3e149c10f5069831209227e5c12d1f95419e06c80fea0cb0c5419c506388d21672830c1cd0361417e06c8127023141760c0819a9ce316d473844f183960764278505b848a07a41565059825e03fa64dc4dd03aa135a614cc9b174e052c6145057818a03341e245cd8b9a16727a8c0cb1ea1415606183c6a0a700fc01e8176a0a30324767504f864a40ca826c5c31c89412e0e981a2a093114c1de84508ccf192c3334f7585c23dd27bfc4191efd411e2b58e5ea08b3cb47258e50a08708e42e3863a9a2f33bc68b830319f941061aa846aa07f12546ea503d9c6e1d247224de98b7237a281dc4f70ab6394281cce450a2a0a6281bc22d03f5108e07484229ca3150c72850359f6208e47a75033899a0e9436587049bdf0cf41c08deea06307540d1502f87020cf2816c381066d40ae27e85e2a053127469c5027850e11d42f0500383be0a6279ac59b20063cd4159501d89ea3914116901d0e8d409611f8df304ea04c408050238a7e3d22360c6c10e3140861c2840ca03f375c722501d8de615da80dc2bf0bf93dbe2f98f6ea03328ec52440e58812103c06083ee81c7038c07290178b9e1672089c01d002e044c7d24f979c5619fa70ec35b06ae))) (q (q (ReplayFast.packedGroup 6 0x28042528a08a45b14dc916523f949a129451f45f78e0217da7a9c2bd1ea50ae615e82b9108148f618a8336a4770fdc2bc523987f615042bc52338aba15d2852c11f214916f62de844d08a20cbc91952378a5a0f2291ac5b70c254856055921493770fdc1fd89ba92470fec491523381fa01b2918c32308a948b62b7922ca45f1acc8654f459e8a03da7a9c1411ea548b6055821ca33f24140a0882aa26b0d542394e39847a0bd471c501f8ad213ba1a6c34d08d51c8e0a78ba48bff126489a450b8b76467a161c4150a15095e07882c304ad14462ff82988a171c8c2858511203e17da8a7c55d229d48ae3488254a45314fc2fb5227869e0c82912c55d0ac627c28b2c4d7220e3c9a7d6c2c722c91c960ef903c8c7703c431d87249e77157479d47258d1a095a391c5e70e461c943a187371f591b6e36d842ca44715bc8fd5221a286052290fc0ab0ade17e67318537043d14362fc850d2309487605581749f5b3eb42fb44e78ac2139a90dc58b0982388413a4925a4362492342c6db0d09486e4a083f5125948662c28680a33f47d48cf521784c2167290ac3551bf1484e018802f04f5484605582189d6716dc759520f98c237342148dbaa41b030c740520b9bca1a4a2c4c5e90b1138e67db8e38a03f407c398503985ae17ea2c4c5830b121c9471b87452071160e28c8582a413182464752079b5236842148c48a40b01c4057808ca35711b423885930b2e108420f8043235614e2901c3930789480677d810ca3ff0bf486951fd9ba238b28fdd143238147e60a88b90a26b0bec89a433d86fe0cf28fbc5b30aa213728fac033006213728cfd19f09b147ce27a84eca3e315b48f7c2fd0c4547b60288022a3d72e6468683a31a1147a60218eeb20c603aa8f3c07b012d0ac615a82b1047e0baa194c4cb065147962d69176a3c716342f151e186e218da8efc14b174147760788794a3b715bc1f54f939f261eb28b0c1e522c1476611f8994a3af243c27b8910a3ab163c2f14e6d9cda3cb28e9c041008613ca8e8c1a70cf719ec32f51cf860634628e6c027005610ba8e5ce2b020913462688fb0a357079c0f180228ae316942a091ab0e69147619285a5097a0e2c2a08ead0d92147439a8571074947262148d328d270bbc7a9400b8016197a272c1a509c9134634984d0853b1aa414e432d80420cb48bb451b8dd21a84249851b0539471e03c8148a38b0ce41e150958dce102c84a51c38ade0f928e0c0e90291457e8af91b0a37f32b48518c3ca37b0dfc19a51bb882a0e342494ffb845a3ac27f3c22d061530c67f38f5287430e842bc44d99ff630c426c4ca3857a0aec4164c3187020cd20fec0890a9e07f25d6cc311946052c5d651b982a234428dbc1311f8937ae2dd8deaa36b30d4653814b176146ce1f886f30af146c620a91af8716124a04ac07b012946b67d88856a3571b042bb51a98c761bf28d3c0c50131469628f852d0781468e1bf8338a333466416982cf1189468627e84eea33f065c011519d85ee45d28cdcc8b029e2e528ccc843059a20ba347c3090d1e1aba8cbcc3d195a052c5db41038266040a8cac04306a6008a896c2cd2259464e0638e1aa323088c8c7c1d122f1463629e84f720761b047bc518b83b208d28c4c569035e063481884eea30f020c03c83c6a30b10542495183807e00f40ba5181819a08d27bdcf7b129145fe2a181fca2fb0f0c1e380331ca545ee2f584150e4545e605f82349bd7154c26b8fc9032e37aa8bbc4dd1936066a731c56f1cc54096179904c932b079417b82b492cb01e404b47119ca21c4438b4277847e259406d8df31f6609da4b2c23f204a067403381d3020209da4a6c94d05e20bbc4b2494d932a0bcc4a6517583ca38a28b9c0a507cd45c62e18dd70816391428a8e6a899f15142cf84ce9327264c44781411401458e2ae82cd045a084271cc2bf0bf21cc420582f10b8639ac28a8e391c89400e11d82c12005222e23a888a9a57073c6954fd789863f5a7b4c5f31ed13e1e2f98f869e7714fc79d514f8a7e458a782c1bf1e093c561b08f14a19b0474866434786ce0d1a776c5f31dd90c76021831ca07b170c81e499986e6453a2c2c2bb0b09265e4cc89968227016c08945838a22160a8b2c23d22c941362ae904c81f3048407c4e8d807e3a32079c12101e5436e05990da840302d410050d1823e434254fc02d153d3efe0578fbea017047c80541a9837606a28b7c0c5225145561bd915489a70e14269513d86f644f289ac2e12269437e1c090dea223073c8884f9f836a3e7a1f1c37b07c545b60e8819c9f5702cc7d54fa781723e9a74cc5ad1d311c9e2df87268e3f046c38f44e38b7e138a37fc02f0dfd45ae0eb86f4a1b301dc86c5169825e3f12832c37520c942461bf9090a07f155481f4f1f86ea3c7a1ebc37707ad09f61ba827c9c4300c471051678ade02ac111503d85ea40f439f516583be0bd414c4f3b9e76413289dc2432275458e71c904c91ef28242a188f6a2c30bdc158515f8d520a7a7dbc5090a1e3eda73ac1d71ce944a60e8823484df04c4083826f21d511fe19a9129067111ee23d804b08fd45760638098889716e426d443b8876112c2ce515b806e047c31b4f6583363d940ce515980d6019411a41958376132c0be81948c7f0f4405986430c7e1ad432291578682001404f515589d6) (ReplayFast.packedGroup 6 0x13845b145f7a5be26520f7c4c709823ecc0f7445583ae46020f7c7c90c4e1f24388845515fe07bc2fb84c1207e475c169822d15ea2cd458984cb03ae08d406691a713aa03248f547118f922bfc0f785d90bee283c8eb82d3045a1c4458981d7046a032456b471196ae4b0c0eb8235019209de8498a9883df1f2496e8b5504ee07bc388862725ba23e4553cb4114bf18245bc48f985a623e2388c1ef25ba1f2422a8b410e2240fc16984c10986243c486891111d64a5448347118c4e1f2222ac4550977182431344558b2e162c2ec844c83df1f2496e8b5504ee2bf42cb84c10b1622440f786270c124b1c22a8269108507be3e492dd16aa09dc4488afd14be2bfc5a08627098222dc29e84c31176156c25d903f105e21c445281ef07161c4213bd2dd15fa14cc2cc84c1098e162c2128aa716822c8496392551086219c13b82b2954f10945ab8aa7085217645b94b5784d22232590d2dd084a189c5bc85d90c122dcc5a08429154e46dc5668ae9029e42e453e4aff8f924b7426086270bb2245457f8b2114262bf45aa8b73255a10a41488293154e4a4c96a88be9643130452b92ab25ba130452b92e30f92189c30489150982295c45f8e8105a603240618af51cf24b3257fc9150982295c2cb858b089a114c304849513ae22fc04482d314e242e4971480b96fe2d5c2658afe8f932c8426184c703ae06c496e8531098213145bf8b5715fe2c3c2658a5509c22d8c3e4880b1cc60d62971d09f15d12c8696e84c116fe2d5c57f8b210996295c970c22d121d4b7e0a281471c994b0e9618b1aa55b295c9568948a5bb175c57592dba10a019474052d9818a4b5e0068092a5ab0b4c5a04e79899639e2969d049066d2dd65388b3507462ce2554cb7515514b465348ad303e62b3a8f6c4c7098a01648f6527da4fa2b3a761cec315314b3e5888af303e629ba578c1bf03862bc2595c32308a52c0658084e116554b3657884cb16294b2e1db8336a593130c262846706b5427622192b69cf307cc539480b8982202c40480cd03ae16642c884c30b160ddc73c8e75213a0c7284fd09f159d4b1e4178191116d4b1605483ea8bef130426188bb09ee22da266c5f70999095611d82c504a94b0e54e8429162929fe57f8b2103e629fa960c17915a54afe2cb85990b22162c0b0815d1ddd4af626084c32543019495052bb8ab641120f6c4c3098a07b295cc1cb0469475e26084c323ad4ade1bf9130a56b128451c52b38ae62c82958c6270bbd4abe26084c722d9429e8538b78a1932ba48648ad2a55b064448a52ab95f6132c5a952a98a62165c2608521098a162c1be837f078e114419d52a78bc20e1c6f6507b81c241ea952c4c114ae16642c58acf09962b74898844304f2420c4a447418a5214cc3a052a3870e141a950c0630a0d4a7e1c1840ca3bb47743b24f7b9ef6284a7b7c5b124263dba94ec49b1a7139de1c18e76a537336c67981f31741354e66e8ba503e633da201cdc71b9e362c6a98dbb17b6301c1e9857303e6100a94cc2eb055d454628f91509df70db477d5297890e177294ac91507f6151c2d584f70ab615d438b84a111fe10648678487089a1824417929511ba11b48ce9066a52b0af40a0840b0d26233a949c269052943ee28f90faa52330141ea8dbea51f014402b840ea51b2f4c663814b18b13bd62d58ef4a517398c83492469f970de47e58467003e0d5a944d289095212bc51852899442129450d4e5d807e010c23947c18fa616843e08e5d10194a1e1798e56a50b0f4c7df51238086448a31dc5eb082a16a431d51db8726476a834c37706b5404e26183550ace44d42ce84f3202641a2941c39b01520fba7a0c1411e8149262a19249206d40e60638ffc9f6b168481c46199d5a3de22bfc2f10c3215fc2c08fb48aff39142bf8618a09b0bd4826528183aa067293fc07b1de149f60f98a68a4f716a407882589f631a447d8527980f2008a93bc17100fe05d293ac5b1006200bc13c5099880e42624f6ce9d13d909ee2d8827504de09ea4dec3fb13793f667ec830aa4e700e433c41ed86f60d620bfc1bd03da05fc0c9527183fe02d40fd4dfd9d5a1cd234dc34f07c90f8629b83e1044510be20a8325085d19c6338869a8e7f17a411e8dfd0e7d49be11e8f5ca48b13dc922526d8b8638e235bc5af0bc113ee35b84faa4d70f94934c37906b543f60648234935b167c79649a5870a43f2397c6250e5d267e8f889ad134a12944cf526789360f02932c13700da0de41c183e68bf302ac2b780cb019217e2931c419090e11b2744c6251de519e60da8e88800f197433c8006a4c301c404e525f86fe00cc01e80bf1ce949762e984650b39496e6c48c37085235da92ccd251a6a10a46124f45824603547a246dba34e3e6c67946958db61a52915c01700c203fa79fcde705b6064491587369e73079479f44cf899e1c0479c525782c6087292ac2bd057620ba736ce6d1d6d494e71f90dd09dd486e2cc921a86530db4194432d8aa60cb2651c2bf194518fe1b1863ea2a702cc8a952518162432a089c05302253dc62d28f7089cf16fc27347358b4a1cd27bcc5491ef1493e707806d007a0f9a926c0391e0d3d5e2d18f569753010c5d4524b83aa09ca2dbc5b71de947d62a891f49bc718c46f152498c620a62923c0ab1bf149162ad8574a4870c8c27a8ef6a483)) (q (ReplayFast.packedGroup 6 0x1e5c47c863d0a5214cc10d463d91f22c1c3cb8b15036e1a6401c863d004e0574561816102c62ad4548811b1eaa49423cbce8315b91a665a780b9016602dc58a8a91123629ca31ec63d169d19c605792608c7b0dbc58685db16a1069e22c84c3098a11742308b5124d22d32025ce7b00962c1a0c9c28f0ce2064a025c04b024a2b748288b508097069c31e804b03721304263916d00722bdc859817d1e0d18f65808adc809706e426084c306be18f455a82831bda18f455a804b00920d7c5aa8b0d06ce03345a6840d079a0f7454880a1000e192231ec4c109860d7c31e8ded16a918f61af8a0f06ce4b245a641a78372296457b817d12f22c5434c8add0c7a1e5c55381a692f302c418189788d331a6452c8af7008a06e456e8a5f152202bc5398ef1002e2c04147824b04a241645514b0185062a9e13f8ab502c22d1a52fc03d0d32296457b8045037214cc2cc820d168e09fc17f828f166a092c1288aa31bb60ad41714a59a55e2c5405880b515224364539497995ba2d1c0b18a90923701dc778479783720a0c0d347878a5214cc1118e7b043d1c8601e8041044507be3cb891b12f21c843c381ef05de24844d982d105120b9459249798f2e0bb439087870a66166417582ac8e431e1c3cb82ed0a5214cc26187211c06086c31390928e4307bc2cc858b04f209d43c3879705da14a42998721008239ec10f8ddb056a0b9a390c1ef0b32162c13c82750f0e1e5c17685290a66086c111803d0e411e1e3cb82ed03de166426084c312f229643c3927505c2267c4d588dd14be2a9c9578ee2954f14cc2618aa71cf62ccc8b38b2f160209f47474aa78a5214cc850821e94bf25e452c87870f2e246c17685290a660c0c1408e79043e2ac40af8ad28f0f25e40f785990f0e3e842fb89208f0f131c26081a112f2297c29985990f2e0bb415a891b03de2a9c59087870f0a4b7a553c4c1101217da52fc91b03de13044d58b2111b9296648d879705da07bc29985990982131c15689ab11ba29640d08b211241296629485330b32162c90d8275255e086a4bcc79705de246e48d89790c4d1c866ed872105cd246e849891a92f3246c59989790f2e07bc59782ff154e2dfa4bcc4c312f6130452f8978923714a42618797098e0bb4299821b0362019c03192c103de1e5c261852905da14cc10d84c70362019c0318303217d1e5e0f7858b0f2e2bac48d85e1257a3b3a48dcb2d0f2f13043cb8979123625fc52c84f5119e167c261897b257625f248dca5916661e5c467891b0c122cc458e491b94b21e5c260897903de1664263858b119e4a0413a891b23323ad252cc4c30f2e25ec260897914b2297e27b897c94b31e5c52c897f14be07bc59785990b162d048cc8305163e09d252cc5f50c4d1e5e3cb909314b1475e298852120ae0f140068ef0a12707bc846c4c10986162c95385de9cf7130c26381cb036117de2fb80410a5214cc17b8e7b0bed1e5e3cb862694b31e5c2948533211a29648eb821d02c6424a8ebc4c3098e06c4559806300ce05e457450a1a1b24b3a849c62715d5423e24d8ae48bef16642fb508d8f2e13d43138b2c9f6742742f14fa1a4ea1e52771c5330a523b8c2cb85990986131c2628e0304e2087410d80a702d605a47d04ddb805e131c262807f01b6008a5a5c2a305c92966294853304362acc5a5479794b21e5c0f785990982130c263858b1cf2376c0d88e03156601ac03182790bc642747678ae915a64b8c97092a49bb714a4299821b043a058c57586091bb539e617082b703de16642c592af04f22ccc11281ef0982162c2f1909d20a239e475892e3121d39e626092e31355376e2948533043608740b18ae49663089429485330982131c9408ab30436087486c816324f92cb60f790a08f2f29643cb81ef166207bc3048b2c96674af48c54797898214cc2cc84c316660a244a387970f2a3ecc96f82b49667130c5998289128d2cce260828905ee3eca559c4c3098e073c0d84a5994b2376c5998ab31cf2162c0f785290a6616642608fb304ea486c9579257216d3ece49088c5128a3adc35289490de640ea559cddb03de2c9455985330b320acc7d982890f2a4b7a7d9c5990a660acc5928ab324ea4b7a73cc1ef05122c92559c03f00822aca6edd1990b3214cc261858b03de09d47018529255e42dc10e816304352c4e56a908d15a1296626189110b1607bc2cc8ddb164a0a244a3827514b24abc1168b129bb7130c16988ba96430a240c88af29607121c7ce4ab395660a0c5814b1fa55e2c7a268c06900d60a520f7cafd03de4b742cb84c1098a162c59084d106ea41946ed83371c0e40fc73c8a550bb22b3c5748451255a27548eb822d03ae2b4a73cc4c120ca13141ba908e89a32c840f788f925ba165c26084c50b1639e46ed9131066e381c81f84d115fe3ecc52ac135052a018c74044d183de44c426084c5066e40fc15b8323098625ec52a89110a92424c4a385a703221342849c1ef22621304262908f866e40fc7038ddb0b2e162c7d9c2690bb2114273cc1ef11f24b74261806500d60df411a8e8115fe432452c4aff95fe2b7a590c1ef164242445b1c62716f52c8696e86271dc92c3e26084c5211d2bfe56884e115d11c463888b7e95fb074c26384c10339283e1b6837316a12756098929291f3130c26390608f934b747724711961e) (ReplayFast.packedGroup 6 0x130426280f906fa2c3419b839f099a3efc53a44cd86fa130c13e872d22622c3404d8b4d02b2121c84d40f98982012c07c83810986141c04d85290a66076455d40f9813614a429884c1098627741f4887b16c1028627c809b009614a429884c109860cfc2668b07014203e41f48b6b10f721f4566887a8b7b162c2f140f9898213141be8337073e3efc5868b0f14f5028619f8381014202bc05885bd161a2ca453640a181f2192405045bd898213141c08337013614a429885bc81f313042628381066e0e7c19f8035013614a42988fbf01f216f61f48a77077a16f43ac86cf03b22cd207ccb0d0ca61314260910f084a0e0426185071e1606cc0ea8a6f14d600a407c8b3114c6427453c4b35898213141c083370a5214c429983e914ee0ef43ac85bd15761b3a598c36522992c1e26084c515c20df443acb0d066e29a41cf8fbe899b0cfc27c809b0a5214c41f883e910ea012c57284c1098a21ec58384f50702381c2668880960f130c43e84c110f62ba4566c4f710fd21d60258b3110e92b262de8178957b0ef4860833690eb012c27c8531067e14a404d83f107d22af456490910b2e11ac0ac8ab710e92b262988521078e2c1c5634abd8a620cfc294809b07e20fa40258759006614847748abd15920f1c5634ac980960cfc298852901360fc41f4875900663ba455e8597212211ac43b8875095e07bc95f8622957b0cfc2cb84c1098a427406c846f10ea2af4223833b10e621e41cf84771f7e29e255ecb7108be2af2563c597098213142c5833b066e0dfc2284abb839e087227cc04b157613e45638ae5098213141de833700ca0262563cabf098213142c58a691d86053c84e8ae515ae111c5ab910f0bc513e655d804b166a2d3c27c8aab888e44c403290ba94e32dfc9598b6c89f3012c04d8b4f155613e42988533010a00cc2cb85990b22162c53880eb1dde47b4562c05302f129c604d8033007e04a45388b4f0a66166426084c5257e0ad40bc80651c0e0b9a538cac5029a052c5384ac594c6053c5504aab961e2776294853109862d1a27cca67015e00940258b4f161e2b1c8488ac9006a026c01985290a62165c2cc85910b160fa456283d109f227742378eef1d462aaa4eecac50a62012c587852907d200cc01f8ee9022e012c5878ac721222b2422d84b713b913e65628b0f158e4244564836f0b2e130426184c5088e0cec88790bd073e2b342378aab023e117c4ef84f913c12d3e2de8ff10a62130429084c5066e0f1c0658ecf0b2e44c42c584510a4214c426084c5066e29cc1e345bd8066165c26084c500d2019c0298061026e44c42de8336969b14cc29880850066165c2cc85910986131c2c580430e5a3ba408b8df7213a3bba5a3c3eb04f92cd60258b31818613042628b31077a3fac19b4b3181863b3c0618f9b02f200cc2cb806900ce014c89885bd8b7a165c2c5832f08a204bc12480fe965f3a042f14b0d898213141be92ca95772c345988abb12f2130c02585290a62026c03c911d07d609f45978b3516be118455e4b35954a2da455e871f0cbe192c8a94abb809614c42cb84c10a4213142c58abb255244c419b8451228a0f1a4edc9db13d12aee04d804b0a5214c42618b0f07d609f4580859f80964244261827d0b2e11ac0ac8ab70982277c4f089dd0b3e279627b89e28b3f012c8488597098609f423584c113be2c3c2628abb0702381c4f284cd8b3e133255dcb6b096e2dca266c54509992ade55d845b08ba2ada55dcb5d08c22aea598c09b009614a4298859709862cb41f58ae104fa0f4c56f8ae521222b8c855846b08b62772597c4c1098a01e41de8f4b221525e601f80e112f12cb65878ae4965313042618dec964b165c26084c50b160e04969910e89f313dc27c8e7c96432bac58fc60909352c56304849c961b012c06d8b0d088e2b945398b078a62036c5868447013614a426183eb04fa2c045834b0da26201a40804b07a13a165c261827d08d6036c01984c10a42131c2628b7116be116c4f087c51c9a461c19b806b07022de427081b116152c061e983d516b52bde333814295bb043433186e509052b0e01e8f62956b0364726474180c601440648740954f10fc24d4aa38496419a548cf5102f1012e0258b5280df031c1dc8098809701bc0258aa315ba29ce0978e8494bf00f46ed463d8986131483441a787721262037cadd034e2d3c0258aa30a5214c42cb84c3098a04bc0bc8065017a01bc54883eb15860f4c1ac8159169a11cc55a846113b9069e5a7804b154612dc56e8a5f16a101be0258aa3169e00bc09d8a5f16a229cc31e86dd0c8a19640d38ab5007e03645538e4d00ee01bc54880b31fa5069e06b81a702192a9e017803f01b2057c7744a7380962a8c08f8125156a2ca4833908b04d22bdc59a8aa714e6053c0fb8828954f012c85c8aa294bf14c4290843f201a126400b83c51ea2024a31ecb4f00962a8c1b78483034e18f406c8ab48c7b012c551802f0a5214c426184c508b2069c22d8ab5169a00fc1ae92c51c99012e56e804b162a18f45948a5f00962c5431e8b29024205740b0816315862ad454880d5034e043432f864b24a1297e1818b4694b314a42998a0f82ba056c10f404b8c7a012c5944979898e1314016927892370e14283463d8c7a2b723cbc547206518f6743863d15b91a6630482e68c7b)))) (q (q (q (ReplayFast.packedGroup 6 0x1605a81f3032a19d433786bb0c860ca4002808c8d170c4c0278f150d8610947e383408cf70dd491e44f981820d72266c145048e26521aec37722310cbe2f785f305c90a1621a84450b3906a6252885c81d7151c827404581d6011455680ad035103ae0228aad015a3b3c0228aad015a29aa022c045015a3b3c05680eb008a05e40348067210216f2075c045015a3a02022c285008a0cbc57080b301722a1c569802d14be03aa197c285008a011e7e08ae4808b0a140228047015a13042638abf01ae0cbc0168a8701622b4c8b68acf22d608d40e58ad11626042c33d9126865f0cbc1428017216a2b92197c28515c202cc86c8a86805b00b426384c515850a161ae80b5099a0a1484d863d0d162c5c55880b51636117c0258313015e2a2c56985290f02297c56080d702c613e41974781816a02bc5458ad300960c8c2cb858b08a62a7496188850296056c560468b8d1611541424741a3e2189a345c2850cae13342de4285899a0d7405a80af016e2b8454a8b1904122c245b38ab90a52165c299859902c62d240ad828508da188c15a845d129e0bc40f744cd86ba133405b8ae1016a414458c44cd815a3b3c1ae80b5015e2a1c569867d0cae082457f8ae915be2ab402583230b2e1304261847308c2289c957909e86bb133453a8a690b2e130c262835d08da0de41ac80ab14c202c48288a6c86bb14c426184c50c7a398c1ae44cd94ca165c19f874114c6034c239846100960c4c19f8a690a520cbc266868b14c113e631184f903dd1d06532846100960c4c532874114ee02cc5308a5f14ce035c1e7832e8e831d0453080b114da195c53e8a61067e14a429885970982130c1ea847307de277c4f289e08e8329a40258313067e2994294859714be299c06b832f08e61a2e27c81ef02c6188a197c04500920cba33ec3dd0cf3130c26282208caf0e14594432f865e04322cfc313068113ee8e8810a865f197c35f83408403175457541c986ce1c4a0bec0d5218503e601f8ab481430dbc2008e7f08f9012e025817d014203e405e8ac881f305f405080f9009642442c580bd165d028602580a102fa03e40e482010982131455e80a1009605f407c8201161e2a541978a810a5214c42618a6102962a141f5859f04fa0f3c54941c9840242441978a810066165c26084c50b1643048988337084a41240e48a8f09f604a409a8a83151a0a0485844fb8e8205e2100c32f040205e42cb858b00d204dc2289130865f42745558a6b040313042628065152d03e60be804b098213141c0910f066e03e42238a79217506ae06b90a481f3012c07c817d035617541c08b29006614a42998b25043e07260b0815d257e27a456241ab82fa02f40d4d07902f105f607c80a100962a1c0be83811652175c596804b01422a1c0d484c102fa0e04261850715aa2b4c0e18ae101722a640908027098a1304887842507020cdc01e80330a62148426381cf03aa2b445679083007206ac5719091078e01dc01180d101ee195432b87131e0a348c14192c9155906ae01c8ad301722a64013847506de2c94537867883531314260817d0d16443a0becb2d15d2072456781c1005200f401984c3098e2b841b884fb213a2b8c0be8ad3161a02e40d4866f22b62ab406c8e4d00ee4b448308ad115463e7a0d4ca5f157e190c57284c1098a111c857833b14d20e7c039820082fb13ec2628ae102fa02dc53484c1215e2b920bec1c9159e0824568817d017e13ec84e8ae315d22b841b881c1005200f401984c7098a06a4534807700460364556811f0f0106a6568803915d22b841b88acf038200a426084c5065e18d433e81a915aa21d40438ad115d2070429884c10a420f1c2239065217a2bfc0d58aac83532ba41b88acf03822b4401c8029065e18d433e817d03ae38941ba81a915bd0cbe84e8ae3024a047c56a8aad03ae3894563832f21792b1e26084c510eb0cec345c44715c913ee5748ae106e22a6427d8a69016e1a2c43a812102462b5492f8ae290eb0724567820915a205f401c8ae9038200a401984c1098a18cc320865110ea2afc8808ac71f8521d61048ad1007a41ec5568781a49a0a141068ada8d172b8427d8a69016e2a64574837103922b3c0e08029007a00cc56990c925a21e0443a907b155a046c3454ac7884a0e7c19d487594d23b0c41540eb8b2e16648a580ea89f721d487941c995d200f42988521165a2bf456a81c716022c1c54c92af158e009c09083c701762c3457192b706fe2b8456980b921922ba41b880330986121c247872d00da2b7c0e4803b15fe13ea586c58b08ea178a583cafd0b163eca580cafd0b1642442f140f9814203e45754acd84e2067a537c4c1098e4a0496840f98096162c5378acd070203e2566ca6f1dc92a5e19b8a798a621484065905494df04dc7429091213a2b1c01985310a420f1c26384c5152e00f403b80230b2e16640af815b01d527760f9819290fb39d42ef40f9a10a1782050c04b014203e4025887d218244c243ec04b10fa2772535c58b165d27a62cb85990b22162c02880c31ddd277626183cd04fa2c0243ec04b14e62c3c06585970b163b3c22844f9879a12ac4f444cd87aa29d207cc4c3079a09f41ea8ade814313e402580a101f22b7c26684c304fa026c43dc5290a620faa43ac3bd15c9133626084c515be0dd443a40f98096) (ReplayFast.packedGroup 6 0x8ec12b45bb8a8640da28ec5eb0a3913662dd84d88f47473c67947a185e645c23cfc02b1e291e6e15d8eb0868f06ec1a3479985de3d4a3c9c02f070e0764749443789aa0c6421b910e8f23046c06984610ef642a2381c4b70e051e3e16f82db10851df616b877c8f1b14cc15a44138b52104a3c5c5ab0c2911be20c846e853f1064243829e8f132e8469783a31a4111be021803f090e11ba3c1c1331fb909e62d88278889316c42248dfa8eff00bc4d2428582660a147ed477d85a20b5440c477b8c961afc8ab472981a64342314c025015e18a22a4c4191d5d1146055856f05ee3c3a160c02f0ade0d542799247250606bc72d8eeb022e11ca14fc5af08a1096601380251711095609984351fb507fe03f872883f716bc94b417d8582077c11d81910b4e152439c87370e623ab43418691081637840fd927103fe095412c829f06da070c0a5812102f91dde01785951cde39923b9c01b003e05223b8cd1b06063412193c36b064d1db6017859b1cba489c011476b823e04323b4c1e71da11d961fd83f513111d561708df28e97362c8d38bda8e7f00bc0368e7503b2177a393c02f019a37fc43e46a99ea61aa48d74703824611742418ea50e3d1aee017803f1d5517a614090c48b67168471a91848b1314dc1e24583882e124a002c3a3000915de6b48bb303ee35122abc4f51bf9109e16381911bc6400a185cfb90615094e0a58ca8811b094c1288bb480bb168479d403384721fa2018c3d51f7d00be02e802f0d761d9401885a50b421e2c019808d0f1a1f0c11f881124ea0b0e14384da811b00bc01987650f160bcc39291710aba1c5c393880480670adc15d8ec10f1900c602e802f0eca109c11f879900620b4c15d87548063109c161805d084e08dc017823f0aae00cc018808d0d761d942e18725204a1ed43a184bd22f61ec22abc02f0eca155c39287a8858700bc3b2855d0aae0b0c3d44557847e1ee2161c7650b86157411b86bb05861622018c0310eca1eac3de82bb0e4a157440844278eca01740179275050e16c490982b7006200cc26d84271021136e179822d1bb24092213c02f0b62484c15b80330f861d9417984db0b06109a26dc7650f6212943d944278eca170c35d81df0e4a1cfc2ae82c3882a1fba019c7650f4212943d1403180620b543b287a105e6453c3f740319e5a1ce438686f300620b543b282c30f4a0bcc8a78804806300bc2d880310066155a161cf2d0eca12c425787390de60b0c3cf879b0f5240ec3a291f30f4d0b0e35d87651e5a1cf431782d5005e170c17982c3046e3e3c93a4195806e1b8a02ec02f0d761d943b582f300ba1e0c2d0805f0eda3b0415b914f0efd017e2e182bf1c71017601787c30eda1dac3bb823d0d7602343bd85a50eca0bcc2e184150b120af43a5402f8d761d9402f84bd0b4a00bc3b4876b0b8608e43bb917b0e8640943bf405b8aba15da02cc0f1184100be0ca82cd00be064402c86bb0b4a12f43b285e900b600bc018803300ba0a543d485c3051240d461384271a8d01663b2861700b200c402e822d046a351469f84bb1a8106562d9876480bf1aec3b280310066017c3c7808d0b5a136c3c9879109ea1da42d0855d2089017e02f877b0d7616a43b28031006602342d684db09fa1dfc3be87831d8e065202fc7650e06017c046881122c61eaa02fc05b00be017402c87eb0ff212943b247278eca00c4019808d0b5a136c40884f50e891c0e01880331bce1ce438686f30e0616b42abc4dd0aa6155a381c765100a458c3d245578a4e147c2fa86bb084a1d9402c80310066017411a85570b5a136c27e84f50e8a1f0440682ed0e061c9a3a2c55d1ca11c066f387011bc11aee3b2802f00661d143b890cf101e1dcc04686ba8ee71dc43a287730f111e761128e3c8f131d94019802f219e1f6a3b9c7730eca1e2481287430c561c523c4c5430aba170c0188033100e112c179901c8ee71d94019802f219e1dcc25787768ee31d143b2803100661e743e885ad0fa6136c27a87710aba394472490248e8b1f643b2879d0f5e1e743f087450e861a4435087710f1226b43ea47899d6e1e240c882390b4e0b347d747e18ffe1f663b28033005e433c3ec47db8fc212a43fd47d98fce1f6c25287d88fcf12a425787e6901f00cc01790cf0eca1e7c25787a08fff1cc46eb87650f3a1ebe2e187d305e6391a3c4c7890f5e1ffc76048098b861cfa3ffc78905c21eba3fac21f0fcb38c410c44cf8322133a3dfc7bf07911d963b291f10fea00cc01790cf0fca12843ff47e9897a3a523efc53f0bf91f5e66a825319f10ae615f82b88f9b166c2294765a3e21d923cac49b0f0b30848ef8c948f0334848e48c208ecb1e043b287850fae477404688090f2a016c02c802f006206440bc8c128ecb1d943c087d7102e1e5416e8f770e6e1a442d48f928f7f0e4c20647ad85763fea3c0c7ad0fae1efc40b87f50f0a0234404805900ba1ffc25084a30fca1e043e647bf8f5a092c3eb85a10f0a39b479687bf0e6208fc3738fa10fea265409d918523760e243e68e6308aa38f23e1c2e11d811e363da808d0f791e2e3d2808d0f551e062d291f1102610542f582351c7a1efc11e8eb703be1a94351851d1eba1f0c407839324291aee3ef84af0fd119d61ac84728b671e34252878a86530c946f041958a7e3962046c5b323e9)) (q (ReplayFast.packedGroup 6 0x2f40bc4b5996de17bc6f98df716fa127424d839f084a116425b8b7708ce10f45b28b59079e43526fbc5f10bde189a6f9c5f10bde189c2c9846d16fa3b3c6f5c5350a4617bc24d849d087a3d426f2c9a305de25c25b7c5f10bde189c5b74de3957e2a642998e1f15ae0acc0a68d729bc30da47504ddb8a4214c41e24dd984c60a126d2c3d121b6403c2cf4d5d973e053c6494d598b6209942ce4ce1807600e46704d579ab2355c0e281b71ab9355e6ac8d570376358a6acc1b9038e070c6ac4d93838e47826c0cf5b004535ce50f8831057620625c4c14d029e2e22616cebb18311e461ea879097cf37d47674bdf97062f7c0a58be698070d8c1e7879094fb0f5461649859b8e2f6c1d18dba8fb72ff41e88d7e8aef0f4c1e78c0283eb15dc0fa87da84a7094c5d948b9915622e445084a51de622fa45ccd4f1a7e1894429882b115622fc75b8de51171206e6a78d3f130a206c429882b1d6e38dc3a488b91155206e4c2818f1a9e206c4c2818f1a9e18c441484a5104d206e2ae881b03be0aec53e48b98ec2395c25484ab1172225c160887e912712944494985930a214c0c78d4f1a7e08dc40d81df057649224c2c5950b32166c1368261031e353c6b986251c0226126b9c8bf105e18c60ef82bb1d6e18c42dd4d4f847e217c11f81a9a3e206a44334d3f847e34fc42282f323e2219a69fc2ed1a7e434c1778847109a128c4254d3f85de34fa6a3c37d081d35062c785df0a0614140364d3f85e2215a3dec5f70f7915d62a086f30d920e9492185749a4704d4065877e8eef16643bb4cd18b62485a663c609193129b601e8a6c985b02bc3c8434386261ad435c8fe10685062e0c5859c9857060c0cd4c2781ae0dbc54b4c1b8246049460b4ba987a2436c8078342973713547104b8b826e12425bfcd4f1b2609446264b358ade2cd25b9c18903612d7e290860e96bb185c5aa8b1691e30fcc4784b17962e240244ac895095e22725aacb55094a2d6e25488fa96ab241c25088fe96a729042508a2a96a33b6c229498187f626025a7c99b0942268a530d17314c12d3605f806c964b03a45924a079cae281a5a4d05302ee05c405e806c968f01040e7806c966b02ac7814b318ac21c944b74b2d9e9e49ea12bc23b082a050484a8256830b06140d04b2981d21674592cf2b02912c6e2d586138c262c66748849886930d541a48f0c962f12bc47e4b13a19e19ec2a44b0f961e12942548934961f24ec2578936961b250c584c93f094224e24a2c5a50b522512583cb9b1a0e054460d4b0187f60fcc43f4aff915621ac1fa8878930b09049408e0493030fd447741f783ee132c48147658eca3e044d347658eca26141fb898095fb32a4663857319a12b76055906a95a3256c17a89f2959325cc17a8a4a958f13f49294ac3890e12624edce9d13b5092625284b111dd00360068249029101ae03580670921276e4ed89ed1469243e9408274858b168c162926c921309040ce4903a3e2240c487450d8b421432481c903094a2422560d20b204911362ce844d0646012a55ed13320992ae613d85b100ce074c8758e1e956b018414a4ab189ee3de2555c247028a0aba547c151172d1c162a083fb0af91b2e20a838b064a3dc45478705096e1b2c1d24a8f864a3b9c7b845878aaa161c8ae8da70c0a36922c3cbc30c0a2f021d0c55d03be08b417882bb0b0a2a3c2c3871707412a8e17985c3057e08f454ec7a11f6e1a26398901a8aff0b540ef857e8d0f01a47a3466f83aa076c13c445784ce066a001c0b10d121a1c337864508ae000c04e4a97823e2b7227dc0d70285001e26085ad0b3900060db80070c920274000800309f52a56099844322092a4e055816e8dab13f4346c5ad0bbd13fe2d885de885b13fc34f42578daa1a342d480f104ae409c2164a8f83be1574116921922fd0a7614e91ba951b050415e8a8ba4123252359c6b321ed2a164088472950703fc00e819a9503025c04c80171ef900a601280290056009c6168b8b077a30aa395c025005208b40fc40f98b4203e479092288b030afc1788e450e861a8431585fb0b021caa53ec5850d0216ea53cce031f9129d6715810294df051c01140f9882a4732017c02f01f129b60178e768bef00bc2fb4a6b805e4b7a533c02f257d2996017912294c700bc9324a61805e493a513c02f23d127a601791aa93cb00bc8ca49e1805e37aa4efc02f1d1926b60179138934b00bc89d494f805e2ea2445c02f1e6d22160178f3490fb00bc6fb4875805e3da240bc02f1f49204e0178f86902300bc775480f805e3bb2406c02f1ddd201e0178ee8863f00bc18f4805805e3a9a3ffc02f1d251c76017871c8ff700bc73747f9805e396a3f7c02f1ca51076017841c8fd700bc72647e9805e385a3f3c02f1c1d008e017802280db00bc03647e1976236041d18d728f870d843e1468b86c21a2a3edcbc303e635323ecc5972462012a085c11d02151f5603880af22051c0e1b78702884f077c21347d382663f6a3e8c23f1edd1f0e01492728f83168c79f47a78f4e012a12ac59304a91ef62f98f388f730e1484047b587264262217c5a5085d0f862b783e084af16a412b459f86c2167a3b4c39b0ed11d562d887548f67107c91347b18b623cf213ac5b104e91ebe1638fe68f57179c7ab47a983c646223d3c0ed11151e968988e1884af) (ReplayFast.packedGroup 6 0x37f43128e929bfb0a8c31385ef0c0e464c3df913123f537e665185d50b9633d46fc8e2507b6441c17e82a30c4e17bc30391fb1bfa0b8a712cca319ea0a8c0b384730b26165c2108e250ad64a0c0a44e258b96189c30382a3244537e62458407072629946fc4cf599460e0c75485d509da33d42078063166935ee2f98d7a9b2b0e0c0318cf5081d35ee1538a6b0b3933d61c98df898ef31dc38f402184323c9c7818e311c5e3894010847e994717541c18ff508b233d46108ba117e6340469b8121006a31dc38f8c6d08ce34a479083670c5131de32f864b0ce131ce6398c771106129443b4c77894612ac4524c73915e21e4258889c97ff15a44e74bfb9b7a328c6bb479198ee2ffc61e8d971e7a36521b0cbfb186a31cc6bd83610f2113ee03a84fa9e7b0d9c3c84f138b5e177a432c7b105cd0cf6789837f10ca0cf2689cdb11b320c0c6c54be19a261ed21e7c3cf07a62f8266acb5d16aa2432669ccd519a606fc6744a2f8126018c0ce4a17942e28bc95a8a469c93391c724805a9e77131426185310a5249aa79ac9d3139212bc4e14cc59e6a33125eccbd10ae62f6264bcc8b192e15cc6484f39807e05ba0c4c56f229238e40c4821c9127224c5acc8af16b2226a449c89516b2224a79bd0511d9e45147ef80ad1e723cdc5c24f399e6a3b1a79bc0351f5219247638f3902963cdc5db4f39986a15cc62f4f37804e052c0908d9317b139fe6108e7f1a21206e139881b1c3d3cd6653857319993cb60e88be29593452c580424f9a3234dc6978765137613dc1278ac89cdf010c87183511cdd2f8e48481a2970b2f8c5c2814b17d12f761388bdc9e57032c94f45778aee4a42792c0b301722ff270bc0b5016e3612346c5b10bb60a441338d491dd10c66668831923463f543464beb9c2e2faa790cd2907aa2fca78ad01502dd3c3e6678c6102962f6a786c1331bb13c1e6158538970702dc05c80b317053c160a38245004536de0318e1a994715cc6db48658786155478983c7072a0ce240ecca3103a0b544324c098ae63022777c77119ed33866708ba4990f052c0a68bc29903321c63a85731901389628f9236943f35cc15cc2b91187287c16988c29a2714b428f80cb0186344c7a84c6380aa1cfa5eece2519ed2f4e5d98bdd0ae62f4a62ccc3718c615cc62c4eed8b6209a42ef4dcf9b8e362c2b98dce9dd704cc5bd8dd89dd316742ef825b1d953b9e26184c1254629c2771c1d51e493b4605f873e85630ac41734ec798ae2f440a58cc49c1b383467b426184c23c9268bc7b11a2d3b0e1e2849c972b33ac5ca815118293b0685387d299b307cc66c4ebb8baa31c273bc11d1ced3ad61e192b706fe03a475781489d634adc7514eaf8786006c1cb8f428b13087c83585889d570e5c0424ea79c062dcc13c48db857a0b5c16988da9d4b49dc0a4817098fb00dc63e4ea38a4214c41e04ea1860633aa74ed0ef02dd3a562908531079124264848e1e9a2710f47f74ba39746344a6c0d05b15563602484c90904e53a4e15182e69d1f0c0c6b34e8d9cc20b9a73fc14d192939de14180009bc7127c5724d6382663f126a4c37f063211fa6a1ce77078534f66a18d491a7a07046b14c2d8b32378a607cc1d02a22e725c4cc2d171247e46074d79850a098c68b4d6d9a222e840a78c9498e333cc73f8d3697f335b46198bf9175e35e453e8c709cff15cc6974e7d83962dca73dcb9d029e32426eccdd921c9273e07482a3244126ee4dd89ef13760fd44e74e75826638ac7e68284984701e406d8148974733ac2b98d0c960330848dc8ba095ff344c6118151174521a657f8b0107ee21a268bc1331dfd304e87a8174937b39d468b424f87ee26f2126c24f1826305c1268c189a4f04b487a4bef97de0f54693408b8c86022a5fbc03b007200d45fb4e6d83363f3c7364c0b98ce302c08e8c16924724941fb89229cf33f948c04d439a92350a722ce45017202d45ce4e7787061efa481d2e325a2240a3ecc58b0fb139d667985731a6d39be0c480229c3333bc67e83051a1937862b58d7d87d60d6e1f3839906b535d689583e7073915f66ba857c99ab06f40e18cd49aeb02e470c4d6f80c61efa6a4c1c5037a070c6ab8d489adb37846b743619ada35d41b08d7c9adb0db41b38d6c9a87355c6a14e6d898e16726abc1b320ba355a6f0c36906e235d26a1c1bf038e350a0f8c1f1120518a6314864521ed246627089188faf01040e5806c849f1f5c127825119ad0be60f282f90445319e090811b18cd2d3601e8b4c9b0701040364d6f9b060db46b74ce19a0a34946708c991a6204846f04e65a1a6189a72dc283051d396672c8dc906ce36fa72cc37106c6370a729cbfd1f7e2eca726c1d103ae09ca722cb95016e33ba71cc7f91bf12fae5f580af17292e0671c80b701662e0271ccb9d015e2fba2becfab1f4e2fe22bdc1d103ae09e2284c57d0a1215ea1c0c381062a19ec27e83588f7f1efc2074e358a4614d41e34e259a2a0c146824e1981622fba1dbc3b721bd37fe0208dfe9c2f02c405a8b809c1f034c0874dff934a008c0c08e089bfb131c29085991eca09e20e4c03b039137ee2f1848f090e04625bbc5ad09ad2d6625484a111492bb65ac8df715d92c3e1cf9100961b2c3c5864b6f8e3e3e647e84b599bee2dbc5ac85f10a6a14ac25b89db16ee0fac6f9c13716cb))) (q (q (ReplayFast.packedGroup 6 0xe1c01080312112038423390c708ca173c2ed85d50916121c24d85ef0b3a19dc24c839f077a00a466980ef0afa30946968d050aee0db46924031805a176c2ea80e1066a038401685db0baa03bc01080e1218e0964018811708ce119401f802d0b9e176c2ea848b090e0e1c1df8409019e2d1c03681b30a0a40bc6708c24877f1f940c4859c806303842338021218e00b42ea839f077e32646968ba517ea3af401843bf81c200b42ed85d501df05ac77740e181de0084070802d0b9e121c1df80e1005a176c2ea81691ddd0efe0ba82a300f2126c2f791c081df038401685db004243b42ea845919ee30945d28c6f0ee231dc0b48bf481c3121c0108499004203bc24383bf01c2126a077c021090e12640108487005a0d0c077816f0156060a077c39f01dd19de0ea826081c317bc0b8816f0176085c07046438ff2470a31fce55080e2d1a1b6c1210d150d16739802081df175422c8e4501dd0d0e5e6849a8453121c24d8bd10c1a0f12077cc25174a32646a48c6e811f182424f408b89360082016c02d228a00842438499005a3f7c04784671a7a00840168df30aee0e7c6a88c5917a6022c233879102b2094a045c08b1f7e052c0ac8afc811f00b469e808f1fbe2f4a047cd3d005a023c72c8c81004237cc6a88c5908b2385c0778d850fb635fc5fe871f0ef6197a077cd3d1c2e00b40478e590042354462c8c81023600dc6f9839f004e116404580ef1b92370c1e887d50c6e08a431f920481df34f470b80211aa2316408d802708b215cc0e28dbf0392197c38f408f9a7a3204010802d1be6354462c848b090e122422c8043023600dc013808f1b0a36345fe83d31e4a0dc438f865f0c961c4c87b81b30d9e2f4a047c11b006e009c04580b118ee1c7c5e9865f06da2fec6e4408b98123012016cd3d0916121c244802108b22b0c23284671c1a19dc6a88e0d21120e7c1d9808f17d6347412c8ba5184a34ec67b8d2d1a4a2fd40e283d5068a00b41a180ef0115023e7068a6d0366060c1e68d1d04b22e946128d3b19ee34b4692802d016a0d0c3458643024203bc682808f03a6354a33bd0d70812018c06087e51aaa127a1a2c03b0c66013c33b86c306891a2e01d868a868b0c4c7f083449587008469e8d51091211647068c6f21122b0c1d98259006e2e946128d3b19ee349408d871f038a02d477d4d558b563ba25fdc3bd077e2ddc6de9125038606f46cd8d5504ce412a1b6c1c50ae607243898dbf06da2fec1de91069aa33bb48394d498e3e3a2c8804d439d520f9a69ec02119b31824739433d9ce20cf41e14b9d973a33646774a6782c6299a661c1451e0931f60418148874315041d04a27859e3e524a7c11b20111ece08d8e0e88af074c22b439987321eca432c01d144d1c9e1c18726901b009c7a24193837e064a1fac5f3129d0f664f983f513a5062e1f3825107d6010c4d640e180f6024a016cd2d21aa3492010c021005a45142ec85db1b9d02960ba918301c2008a016c0210bb234e2010c0a51fbe34e43a08021014a3f7c75d4021814a3f7c0528a110706421c1d68ff50f66180c30385ef0042203401f846508ce045c432817300ee00b4011818b07b1219601f816b03120fbc294859c901b029401090d902dd0ac60999112814b121c05282b116fa3baa158c0a50baa219415890a71019314e01d8c7c90cb17bc05288650fa62d7e2c58b5e979b17bc3e948658bde0ac405285d51d810ac6052802107060ac48a090d708120144060816f01b2119c40390bd088a35e43f2c52b0a6a0fba158c487014a1f94158880d82663e7408080df10c91f9624385ef0fa60ac695b8e94814b121c158880d014a1f9424581791a71203640682b10fca0f3422c83e70633119c35942b1901a1f940108bcd18a61f9440680211a7212247578e351d6240041e1848b02f20ac4175805102c20c6263fc5ad0a0a177a629c0210fca203419e83c3179b371c787886894b3314c5e68cc2901b1f948a28d388fcb00843f28a5918fe20346f983e708ce05da406c7e518fe2964010816307ce118c0b183e7008637dc2e58161101a0a841718ca3935a398a63fd1450fc929663f28df30fca3cac2ea802114b22fe68f88c72979b052c5e64bd1a346419420f847296ff3cbc883847294b33cdc4eecec707a62e124dec0cb08191f963a087e5004202ac3c2862518e51f96010874102de3ce42328467022e18942f785cb100e16743c2818918e50c6618c82790b363ef44d246b397b631846038c850d661c7a010c0210fca057468947e5804234e23c8cd850fb6394a1b0cd6b18ea0a046b2433582ce3bba010c4870041060e060929e804347c401085cb0c4e1754303848902ca060c0ad81691379060e2f7807f007a030494f840f23260f746a1847322623524408818307b100866518021090e45a2010c48723e2328c76785d51bee018c2e5815d0c4e181c0108599054e039c8fd814900321f92010c06300ca3f7c8a28251004209e417087731d6a0cd47ff8f6484a30f9c43d8eb88043057403280ad00c63f7c8a28159043229642ce841f08c63c9c0108e0303620cd40bd8d3d04a2248c3c8836106062dfa128cbf90f2231fc6a88daf18ae2f44090828104a22772651cca3090e358a69ecd571a79328e75d8487194533d62f98f6c994733d465183830b9637e40318d9507b6) (ReplayFast.packedGroup 6 0x1a545134155890e008450988bf056e26c40a0891503be25f411e915f13ae0a9c1c9815504af0fc4731415580420adc2438a13136222fc48a81df028225f411e915f13ae0a9c1c98155228a398a0aac3930042092415b85ab090e284c45f89b104ae252448a8141091612244be823d1d6e1a8c353866902aa021c18c8463248d0c6648a84150bd620542d585ef0b3a334412d8b9d1c0a101c31f8d412032295c2d28f5c8493008424383170492126c18c897505e60bdc6d843198042121c18b83c104930924920805f8b42094402f839c862f121c0108475149e297450988bf1f6a1cec31684b907e22bb43e98021149e22fc23a8a5d14263ed439d862d09720fc422c849b14820c5c69c84a31d9e3f7c05e831922e5098650989b11482252448a84150b5209841e385ed072a1a8a1cec39d12dd0f8680c84ed054d0f1e75b897c878338f4252802c873b09442528aa312e90e5640a82c120320cf6937897c862f2904153c261094a0a8625889f084c3293c25189f8805b29040168a3084a3269c127c17d1361092691f8a5c840f0c8c380417d894a268205fc73902fa1862016c4ab13d5008601680bf0a42008424484870916093c1288207049218947594207804202fc01684890916093c12891a70982130c6f6905100960c8c95781ef040e1824130887b041a4b8c3c48adb05e62562130c04b064613045b492e31375094602583230a6214842c583c120ae475c3048c62849f02fc010848720a200b46f1804b064614c42909266849337443128f092119081e5b6804b06461304261858b0912122c1e58ded10f6202c4dd402d80420e0c837802d0e5e0922016c021070602fc32b80cd00960c8c95785990a4200b422a8e050c12121c3df82b104f217dc171402d8cae012c19186271016195c26084c30b1600b41cb80430e22200a05fc0bf0b56081c2f782a7004202ac2b7825107ce062c1f583551cfa0b8c15083e084530cf41e383c30b96175418b837f08fd081e24380bf1d1202fc0109051040e17bc1148d390baa181c244839505c2093c0e88cd108ca10847978f65003205246f8424f817e0e541708021054e414410385ef0916376411491a71a7217642ea86070b5638fc13c8261073a1e1412783fd8ad247ea1cecd3f10d236ba130d1a70bde083c4e78260872b02fc0109051040e17bc2458dd90452469c69c82e30c0e16ac17b8437040a029c1ce841f19ea09863c28c72845302fc77a85d50aaa12242f782a7004208a471f81d122de44a41308eaf00a20e540cb8811000d0e561538021017e3bd42ea85ef091215541148e3f22de3fbc17181e521ba0bdc8c84229872a3bc493f801b23464692103c499004241442458489017e182430583cb054e081c702916b03ae182c3048e050c1a17bc11482e104b63ba4346925d08420f1463e816e8453122c14a4207893202fc304802104523bcc245848903b24b64170860b0bb60f2c2f78dd90c1a414415382b7040e05cc75491fb0ab2082c5fb8d310aee0ff44c488ef12b61c944f943fd87fa2e946128ce71a0a2fd40dc81210c5113ce5688988840f083c1018207139e0ebc6f6816f09ba11946684229845202fc2f7802120a2182c24584890c1213be1e5843782ea05cc8c184651af62ca2103c43708ce081a21bcbff02dd0f666cb811d19050e561ca83c6879700f476840bf890e02fa1dfc4ef0ce902fe01080bf093e47c431390511a71022e04583d907ee26fa05fc021077e02fc76791f10936189c69c43bf8e820a9c010849b077e0f2c8a58fdf02e50f2e7f783c320021c84111837f03961ffc94e43bf85ee0b9a1cac3952389081e107820709e50d16296851f078e401c21e849a854f00841c18ff720de0e4c12485ef0aaa0814010838320de3fdc1c982a7049215541a285ef0407080c1078538872f122c3934345a28a05d2124c2491d1a189a1a1c53f1c961f7a153c02107063fdc837839308ce491a124d145005339cc69c402180423364014402d8b1623e42ef4029805200b4538914515d500b60149079257a05e45754029805a1754243802881170fec1ec402980421264045802d005204dc2e7802102f237ac074815d0c3e056405e8fdf228a0d0c1a2860d054e16741288463072e15dc11688f3049223b21cbcd8518ea2ecc61b8d7f17fa0d8c53e42a782b2166c153847318fa48847a884e91cc609f2045c021011612621b6c24504820b8a12cc2591949022e0148021005a04dc24d8179017a0db404580630bde0e1c5a48465202e2dcc10c436d804200a424d802d026e022c0bc92a1228a18341a18161072e11cc09b8179017a4a842e785db06da14dc29683af09ba380c10e439780a2018c2f785cf08c6405c150826105c61374651827c86db166c7a8843704f208a617b82e28117008424c8029005a04dc280838706da2d241b6808b005a00a409b802102f201447ef91450bde14042ed86d5070e08a42968395072e0efc2318811035e0f2a1dfd01705422694171436d811600b40148137004205e405e8fdf228a3a242ed86d509be0d0c23381611e6203848d1831118e64a3412983350a460efc5f2836d18a9148e1818cae877f052c5e78b8706db0d8c5d44335989e2f240a58cbe84a7094c61b4259975e052c61940ef99762f140a58c4a81c3401c2c440318a4614d41e24029805a)) (q (ReplayFast.packedGroup 6 0x2e520ffc1ff0f1a1f5473885ef06361f6c2d7848d091e276c3ec8f148fb702ac4ed47d591261e3418d87d5092a17e23eac1ff0f1a276c2ec85ef0b5e123c18d87db0faa417c54947d98a6214a479d863d01c91f563ec87d50f091f6e2f7843f0c122e2485b87d5a1e63c523c6c31b0c4e12ca0ffc1ff0d47225445746299a4e0c620ffc1ff063612ce2918cf686b7177c1488ee883ff0d6c18d81ff096643b42fcccf30a473354116863e8967189c81f89650ee617bc2ea85d90b5e12345808605086210f45bb84b31c3e09cc48480e71c42018c0a4912b081e01fc1f389da89673ffc0d08903165107fe24685af091e189c2f786070c120b8c29180db086a098c6bc8fd70a5207bc25987eb03fe276a291c5ef0fb203a4910856f13b5109e21f8daa87b3304c0b9431b8636176477989db1d9e02f482891451bea0c6c2ed85d900c6174c79d8be122a20f647c2860f0bde10c477443f987f2166c35143f987f216643c643f98f623b2a1ecc49d1b9e18fa1adce3d13b50c6e2fc82f720a217e417e8ecf228a0c6c4ed91731cc6388c916431b9d9e37d478985f905da058c0ae91451fbe3b3c6fa87d50b5e014403281611bee276c1e68f3b22e64544731876906360d6c6ba81af083a1fe42ce8e2b0486109c25d88930c7e3cd48da822f1d8e0fe42b98b8517b20f6401a8628884f19d421e91e50a460c5c79a8a1719aa109c58647d5a28a058c8ed89da8f4702c473b43ef8a5218f41f745f99d9e17e43c8d1f113b51e2651089f1095a28c23bdce3101451c9e295853507d51c862c685de8e2732c4620814b17751c262da86108e032ed461c814b19551b562c585971656012a353c04b0646376a351c88b05691a56013802517191a3e2c585990b2e1132346c069228d02365c6808d174d11568c0845503b307642f146678cce34d2345c1e71d5519de03391808ceb1e2c31345d18ba21672333c4b71a610c061808d071d4233e227dc4fb0cce3ea2085c281021519a627e89e08c7f4a24527462d9bce28ca30cc90d119a0bd446b45ed91ca260448543bb818e0eec8ae445f8bda33c45f88cff18d639dc67143bb9e660eea1f6cc951a6631b422f8d291a42035c2cf83ed0ed5182e4cb8b4e8b93437461591668593218c45e82c9105509262e4859c8117022c12445ed99e202c45f8432186fa0ddc19045c1835e08722c4c5c10b8625a22bfc8ab1072458c42645618e4a25d2291c85f115e22ac43583a11051146e68888930a2f0b4c66a445f98da34a422f8d328a03077c2ae830b845a0c2a277d2a11ff910de0458a4e87c315342bf4155852605521e3c8db10390f068ea8274873b34cc25b8d2e872f07143894301872e0c0417f8ce8872f33ec1828cec872b189c6d54317932e26a2018c031200e47ea14ecc4d197a052c5e3425193a60224486424993ae0fcc4fc41538f46340202fc95b096225b2016c36306d236ca014ccf3016a2e82002c05f005a00a45af85d500961304263848b02a641447ef8179228a018c84b819d16f22c7453d8b691616001457d415380be2b94014405f891600a429085310912121c898802d09322a44838402d8052121c24d91f116c500a60a9802900be0b8424385f30fa600b424580211e122824455894105ee47c44ba80f10512293c1798c3a845300f402183e680bf47c4016802100be28c42438a091156269c0a08415056e293c1ce82f10baa092202fc02d0042121c5048a4d23e2017c52742058ff20faa016c153005a00a482882e1090e17cc3e985ab0916122401091f105ee3c2414e86090c0e09441ca8317007a2d348c790d9040a1e146bd841f01563f94114913e862f17cc21b429d8be60a72014d1f102a6189c014429d89161224277426182820a72016d1f1005900a68288028805b0c5c13085d500590c5e0a98225004224544d8879b12f909862438021062e09841ce8a1284c309841ce831684c30c5c0a980211362122440a848b0b561cfc064891503be0e5c1e582b7148209846a1817313f204ec14e82ef12f909860108a410912205424585ab072e0f2c2f78487041e128c4fc818b04c10c5e313848700420c5c50984a514010c5e01082b7062e290451f89a10b4249b44b74317894a0c5a0a9d1f102a50c660ba82a302dd0a9e179895082ab0a440364153890e008415b847502aa189c2ec8609179a054c170831904a33dec4a4897d051230f20a9c1550baa121c01082b702a622ac4d38a09149e28c417884150282092628d87431cae0f820a9c1550baa054c016c021056e09442528905005a13b4598901882a7055431386070bde121c2e58bcd0c12176401082b7117e26c45208141054e054c2b780ab031647ec8a28c9482a722fc7bd8949237e30d411d830302a505560aa8249090e008415b8475073a0b8418cd241078222ac518894112ea10542d480f106310f061ca84a5127a25bc513828905e61a3a1cec4870042490401084870bde0b8c2458489056e0e7445589a70ffa28c4485897505e2050420a851b1f5a077c354829d0e121a9c4e889f10dde124c28b88090b4a29141e08e050daa31fc27a901900da138c203833f22e50f062ed868d1ecd0e7612884a50fe624144b787250ac2158c80c82c113d50e5625288a082ab00845208021090e284c45f824908ea10540aa82e11ef625244be85a90633) (ReplayFast.packedGroup 6 0x8646db8ddc8e27258c1798a0c8e1f0454784467981e2253468344378ee60d641bb827d006219e4353400197da31a466f800119d5022e04584368e1332440a68c1c8def121c20c846b07eb051c1fa46f1a0ce41cc236463986de18e2089c107020a3e7408946ed8606340236dc4b71a1918fe31f89248d9b0af446146a9a19e09f42a446a3860646d2335c4711dae11b41bd91e28c7f248c49345c98e02144418187128b83052c62345ad987e32bc0a58bb88b470c0c14e458780f64422044d1f10111160e0318ab48a334a8483b81788a2330bc5d5814b194112e681881d50aa63c1a259c12f21c9104e4b784a312b90fce4e583f313d50e561a583f1073a182425b8d0e869734bc3048d0c84af102411d8d30817f0bf42594089801e0d2c5848089069602fc5168f590e62102c50e82cf04ae266c7a081df11fd095e1a58257001d02fe007834b04ae0224007834b059e0b944f684a1017e0e521a5c00f094a12a41a54395893a0e52044c089001d0f660288ac48423052c62d40898422022412bc3d913d90846586928909520b3c044855d094a276c4b3879d0421022604484131272266c50e82cf0282095a209c089094a0d2a16ec6871d09095e4b582ef051230c2044cb0d13b60b8c0448393207e12a416e841308ee1b5c37b825709710b762508a04811312a416e8b5303de0b3c2f783fb19aa022411685870ade479c5d58e6917790b7625089cc847708ec4da83fb13c508ee1fb89c4835b052c665416d89a2178a05fc2dd1346290c483893f0fee290411d81df0b4614fc6f385110e6e0bb436b8413140a02ac2b780bf147205b46f481ad0b910b7628c878f05ba2312198c5ad0a060cc21a5c34b143515fe04b922b0131150600c801702da0412291c785054634621ecc2f7015638f42288dd1039643f41ec434b91f624d48b189668067171c01942d98b520b641a5451992960b6448b44238ad2087a20bc77308450d2e25e819116590cae27e91648563050415841e383c61702128c5b104a10c6e5ed8dab02a2318218bc56706963c6a158c2ef0d5109460aa85e0825704ac80a41fd8cde4a8a0fcc4f516ed05b62a9831a801f47c400741578afe20a2007c893062e003c0ab8555091a276a0abc31702ae47641588a25062e003c09d8a3514a2243416f854d149e1f7c29187390e620e4c3ce86f30dce160c28982570af1055e1588a51121a15340078a25062e250c51a8417095a27cc0b68157149d05b628c89770b8e1eaa0abc39314a224342a68f170e721a0c16f879d22fe3b847b08087148e063c2a98de9093628341e483231e45003e1588a25062e003c51a84170c7e18a44a181f902ae09444869161149e08b43a5849905ee05b20abca4f0276055a0fcc63f062e0ac42d58a4f144a24341168251146a105c2f9894302ae04ec8b086090db62ec417b8dd11c5a0caa0abc90d045a0b4c12889d3146a0e2c2a091af0dda1bc436486830de619ac0fe81570a2a03c472881f9141918fe1588a4f093a24341288627045a1d2a18dc3330b7245da158c31706360ac4314c2e12339188605986cd1f510ac63149289161a12bc158890086370c6c5108a2311fa0b7c3ef87311bae40944b4431b862e0c6c11f8995028e188417b81e513b638f41c991671cc618b60e5918086370c6c314ca21126e23f48b189688637189c18b928905ee0c6c74d853f0aba276c5868b5d0c5a0e4c71e87391cc608948d94621893a2c5c04b84af139202243138bda8bf336a422e8c78863712742578db105e625b20b6c5af0bc217740ed89d520fa3b3409a816d21e638ca18bc3170636293c486822d0f3625da075c5a501d51626171913686373c4431f85891c8e1d24317831a8a130fc428445f7a542141c3f3838507cd15862d6902a8a4712b44f944b39cca1882246c3930f79112e2f98d1687df269c2b0890a87531e143048b8886870e4c2aa87bc865717dc80a817086371ebc58b41f989ea24344e9825103f20ea40c784cb0646112c52342b1a2c625b2007d1f1001e224a066cdf50561003e0668df5001e0ac60358234819b0d0c2f7800f0636276c06682b10aaa0e4c0558e6302e60fbc10142b1891a123c3ec85ab0bde02ac78a40cd801e0d0c8a589db091a123c25985231ce2155415883930baa03343df87d70656438c94545238966276c2468343001e3fdc29186291ba9148e4ed848d001e3fdc3ec83430b5617bc18d8e63015615bc29285228967276c2468343001e12547fb84b30bf21c24314c5251cc517e64ed848d068612543ec85ab0bde0c6c30680ab0ade148e31491fa8967125479a843d21da452c2ec85d50c123bdc66a8f2d05a60224139808d16190d0e18d8627253a0c6c00786272052123c24685af0c7e276c2598e9b0a460b5c112834307e20ac2291c55d10021cfa259c0cd1a721274158c3931cc507fe387816e801f224c25981ff063617e43c686a31dea003c1c3849120f20c6c3c6800f070e1244096816f0bde37d43e989db0152148c0498ebe801f1e342aa806b1bea0c6c3ea8a95001e0ac490189da8fab18fc70683b90a463afa3c6c31b253917e618d85d90c4e17e485b86090a462c722fcc6270bde12cc0ff831b0fa61a8c2fc86270c122e241d883b91cc6276a351c4990bf112ce351878d03fe0c6c2598d631bea17e43048e1b0a46))))) (q (q (q (ReplayFast.packedGroup 6 0xd761e98fa8854b2f042e08cb682db371462b84291b6903c662f8dcb085236e204acc6517d2329c3d18c9e80fb0b8c1b682a51da621f202cc0010112016403e809501e235b458180c720ce11c41ae816e81e3001483380f101820d7423840f1a0ce05ba04ac07d0002022473f800500b2000403e8785018e39fc8f8832f0c4e181c078856f02da14c41d6809482db1ef417140f18c4e16ac0638ff5204205b203ec059000247c431385ef0b5601f433a85870a42155458086871dfd01f604491f10c4e16ac2f7800500fa419c851909b083233d4594407da3e2189c303805900020b8c044829f000a16ac2f782a9232611542918cf300fa426c67a841f0dda13442c187bf081a1e941ed847080fb33cc71e80891fca0a543764059800247c403e80590e0235b202cc07d00b200048f886270cea161c2f785ab0a422c046e88efe80fb01648f880890c4e17bc301800500fa03c433c83a88cd71e8438b40f1811247c400286270c0617bc00080f10e961064237868f0cd61132384c76505e2022a2bed17902e90a5608a829481e303c40ecc2a305c503c600091f10c4e180c04480051a320a7c69785ef073a03c490e816507ce21ec234906319ea2c92078c713184203c43ec407da2d6076437a4059800202242be80591602419c6b692632145016603e808900b2419c931466b9af62c9203ec05923e20cbc31385ab0e95016604480050afa0004044829f19e634bc03e85d71a6e15cc02c407d873a1e1403e816902a515f68f880010cd615f4380ce7f0c4e1c04082c105020e005c03080928e0340fc2bf466b811200148f88089065e189c2d5866b0cf3419c931874a8cd70004044829f0cd6175c6388059873a282402c89408cd700041ce90d900fb022422c807c8afb00048f8857d0b0f189c33a855512c915f600082e30546386c2c1815280fb01f42be8d01184234bc6798d3317e6070c013836f0b0d172625b8cf08b0f00d437144138f5e322a1fec7091a190fd61b783691a3d01f660d83f48003022400083fd0932106493185490de2045c8678375211216bc04b809900fa160c73183811bf50ff604483fd000247c431384990bde180420c9263090e1bc408b90cf0daa0ea437b8b2887fb00048f880890932106431390750bde180493184870a921bc40948161022e433c36a8179052a19ec66080c91bf615845b9921107010fd667f8121183d0d0e7ff8817022e052202fced709a219aa000c05f00020e4c1a18fc11cc50d0e00091f10c4e182430086050bde017c1fa83430ade47ec3668ad687eb00048f886270c02181430485ef00be02241ec815d02b605641fa856f0f0e47ea1fac393028a051c82d881308260ecc3b643cf872a12dc5cf8151183d00068f886270c0218142f7805f00020f3c26185690336079480243cf811247c431385ef0c02000402f860900f2386c0328051079e0bdc0b387731ffe0d6454243cfa1b201e477887870e7e4702190c48b091201b2126c47109d2478a0c2c4fd16ed00068f886270c0a022402f85ef0c1218042c3800105ee460c6ef87770ad2330c3fd859b20b60cb40c2824d0d1a3f9473c8321036201b40608218849b166c0448609207e044c8f887eb200e1f641fa8d030bb20932000d1f100be189c2f786050c0200040cdc4c307f9000636691f100be3ffc04486270c1240fc08985ef0c0a18042c3843700021a347f283b31cf2066c0d88295172a33e41818b071732306466f8d091a16093466b8167016a07cc63387c280030224304903f0226180430285ef23e21a9c3f5803101d247ec59487d9075e052403f8b81079e059c101821508e2176467c8c0b051200021e7cb0724ee253423280f1072a0f3c279458787b241d4860815d02b605644de86a701d2104c7ff91fb1c6215a410c90511dad104e0a3905b10221fbc23983f50789017e044805f07261d043048605207e044c20983b91cc5104e1c9808917120f6483a90c10ade02ac73187b514c6277c4f443b1859e1c0404684a50512232a02fd1f1097647c43a0841300be17542ec83b10f3a0b3c2e48cf887634584044903f022630b45c483b90faa0ec430285ef23e2161c60c87ab01e219e4101878c80bf4584044874108261fcc81f811317120ee41de91f10f3a0b3c02f870f19f20a243ce47f3811240fc0898b8907721f548f8839522c2161e16787f3057a129448f441381121d0481f81130b0e41447ef85d9082647c43fe91f10e0217263ce828900bf017c4bb4413811240fc08991610d9a43044de91f10fb61c0428887ab0512104c11683f71191161e3a08601207e18142f780890b0e43044de87f723e217243fec2cf0f39172683a8089022643f486083d9011229542f185c902c6058434584711dae205c27481e28b0f430483a83d901861b3c74081150bc611c476b81ed09d2161a3fbd1610112044c3fb91f1059e0af449084ab12391fde3ed84b7196a2efc0a58c448f1f30640918d0e8e1f175c3c7870f1be11e3e089878e87eb05141fa47f392620fdc4a447eb981e0d2a3f3ca8f182d1f6e6598c4302962ef2046c08d03e630a23ecc79d0f571eac1fb8931094a24aa3eac70906951ebe0a68c148f5724bc251893c8f3b250c49684b112751e6e73d834a8f1f30646848d0f08521e366478ba313251d2e44681071f3a41fc8e5473f9bbe) (q (ReplayFast.packedGroup 6 0x2f40618f5110f602241ac826908d6417c0078ab7047629dc5b58af903ee2ce2022c00100960c8c29885970b2214842c583490bc2022402283c501521a3c85e846d03da003a054c49d0b32130426380a883db07b45b884b716d10d2696d802e83db166426084c7093e02a6304890e808b00bc85c8000805f000402583230b3214842c580a9005e297c02285e10b7a07b43dc838500aa018c03381d50f7e385413a8a6b0d3107b62cb90ab10f607b2022c001005e297c26184c7211646dc2128ae320c22a241a4863915de01140b38786808b012c1b5859708da011431f863d156d18e61a484c3000200bc70982910982246a1a4c001005e297c02580a921c2422c26090ab10f60d242bfcacf15ae29a40fb8ae88693165c0f6c1ed08d6003a017c0a9000214cc5718ae50b820d24304849d09361a9c212857f0b7a1ee40d98fe5039e18e4769802e8c73012c1b585970986131423680450c72443455b863e8aff09a417543498002162c37b85e0815300041a485bd01521b6c57240a98b2e42ac007846b08da07b401780a910f50d26572806f06920004845804b0646165c26090ab001e11b4017807710f62b849718a8707a627ba1a4cae5000204c42c585970982130c26285d70afe42ac007846b06f60d241ac46f784d20222378c5990982131c940907904ea385231fc04b005618fc7c446db877240e2311c60905d515fe1dc80c7215a1dfa082c5210b16041413486108447162c2ee81db13a9000629485330db6000431185bd02ba056c55982228003000436a804b064614c42cc85210c4616f4044866f0f720f1424c857e8c47165c00086db0a52130c2628e8100ca014405e80cb10f60d6423589db14ce188a000c6db0b321304263858b241a17842de80010cde067413c46ed885203da36dcae50daa1304261858b0db601bc15c849b0c1217742f087dd1e151b6e36a85990982131c2c58aeb0db6126c24c86090d4e386c0318061257a067470585e28db72bac36a8b1f0c251b3636a849a8cf3049456a467595e22c4231fc11f155918e601c8037155d184e56b8abf029a2a622e0cad714d2053c55f457f959629ec0a58aa48afb004c02981008a4f1a3c7e2441380960c8c29885211d8506b65eb81ad18b9007600e810087c73e644a7421197aa084466440e78b2a039c91043dba33633aa07fc0ff19f10d0e08e812518d50ae65348ad702a22a6215acd150a4e30920b6c16d0ae603c2157c41319d5086e6ae8d0e83ff0ae468a41e9883a12ca0d1cc2b1c82068a044c2af14aa02220ecc80f056902365378d808113022400082af011a076400284870ba6184a0ecc0011a720224739808d81120abc04681d7052a07646f881690af902360448001055e15fc08981ff03b200f404685ab0bba076c14a847108da165c20f83db02d201fc03e834303d234e41f185ef093234ac10d43db83fe0f6a046c79502ca023469c457fa4c619e40fd41d98112044c0ff82af000219d42bf85ab0bba076c14a926302ea076431f457f80020224157857f022a41f40fd929c8aff19d4044811303fe02340ba8b4b16010ec686783810a9107fe0ff8639055d07fe2e082af000202242c190d9013207fc1d881db0bba16ac175857e8cf3045483e467581120abc00081ff03b617740fd85ab2539170615780010b82022231fcb19160118e62c18e1a889711142254603828a1bdc86743b188320ec22e0c88d026241f40fd43db8002022469c82a91c650abe157800107b602222d6c5ab1f0a168e00285e0889b16b4181833487b716ac76c85e1000a184a15cc72319310abe157808907b6045471682b887b70abc30180010112414476e42e58b1e178215cc0010b810abe00080890c060abc00282e507b617840ac81610c710abe30180890226000476c82b90936113476e85e102b205842c782ae889b3f7c18d42b98572180c00080891db211346c885a31ad118e62c792988c07000404485c19db24a722d1c15d0b451136000829b093611322d1c3031b3d161e7e085228aff126c73f4527829a3262291cd15174a054461244d188320ddc23544b3866616e4229444d98c2333c0a68daa879f0f3c6c243db800a3b721e7cd7f17fa35dc6d28ca8820b15fc738810485530aa437843b18b5e4122089d06724c6044a04ac09519590cbe6c78cad029e2eda050c3a301410aa620c811281ff03fc5cb424d8fce33e207fc14f19190236931849a80bf1b6c6874059879e1faa000d1f10002016402f808d0c4e19d42f785210965023602f8059025e03fc06e80890536106400091f1065e189c2d584870899017e000805923e2017c313907514aa19d483685250aaa43f40d182dd1f3609348cb8e6322c21b3428887db011618fc144808d07622332126d1f10002016402f867520ea43f4293851f141d063625b863880fb11c4021881680bf016452a8089000a47c431385ab0bc6017c03e818d05c611b42cd8994831b01f483a815d08e20d5487e8b3480fb430483a83d9065e04540ac815f13be1b3c530887b00fa418a02fc05914aa022400291f10c4e16ac2f1860720ea0f64197800107b6017c238846d09860d4c126856122aa166c0c6899505c5063623684210b36450c91088170552068c0c643dba18241d41ec811502b205840bc86cf232e03242d191b4875b1634236436d8166) (ReplayFast.packedGroup 6 0x296000826e811f08a4321407987061342022c11d008901ae2b481e280cf02940b9404b8b4a1b2a023cac91cfd01160dc8e5a805f16bc5a8400180020f640174001805e01148a28000808b011400085bd0f72019c742802e808b00bc7438001808e00bc828804700020114017806b0baa012c1918521098e41d47b2807880d7011c035802f026e162c2ef92bd02f100060228047005e01ac00085990982131c7ef9075033a09d40829073011d01ae0178e830bb61764538802f000213042639075033a02a2023c06b008e16f2035c591016a1a3c3e485d7005e01ac860871c80d7012c1918ea3000201aa05ac02f0002012c19185310a423a0405e8f51093a3a2443d8c72811f011401780010a66166453382ad03d901160478045005d023e017858b011e032c597802f011e41d43dc408f811e162c05a85e31d0600ba05acb33011f011c2c585e31dca00bc047800100960c8c75185910d1e01aa047c609241a104a023c02f0982130c28c402f95ca00bc07d80b5011e011c2cc9073255e09d207dc04b0646023c05a92af008e2a6c2cc8279005e2bac2ea800109824b8c41d40b5805e17645bd8533008e166401780b521da0acc84585210b16176430885db0002012c19184c11686202c0e940b5811e130426380470b3202d48b68e08816b023c01781391e1102a602583230982202c459408f808e00bc57585d9216d01e6025832309822cfc58e8b7915f64aac0f84047808e2b92035d0a70096130444788b3064a21ba023d1f10b16011c03584bb0bbd01ae100802e808f130c262802f000a49a42ed85d9016a00040258323098223e4388880b116100be0238079005e16f43788ae50a5200bc2de806b0cae01e40238a5f0a662aec3dc4047805e023c2de85991c3e067c0008046811f00bc2c585e103ee2b9203ccae5020e01e401790b680f307bc01785bd0b16178403c804b0982130c304806b0f72195c36d8055036613bc054839f05d607f421280fb0f3e201c33e8ade80d700bc2de8b33215600bc0f785bd159a023c099806b00f20004025802b0982229c414875d0c6e1b445718ae115a612141168325080907f62c5802f163e17820f7c1fd005e42dc083c02f166616f2023c59904f21b540238836805f16440178131020e149c017810721c208ec8458fc104ed041e083802f0b221a3c5ab8223000214843c585d70a6616645ab82b32116012c2608afb167e07bc5bc422396f6041e11d802f211601bc1118257005e162c1118ad70a4218442998599020d088e1348623044509de57582578bae012c260857e847700bc845800100960c8c2608aeb0bae4b8c85588a683df132c0e9c8b5057e2182017c02f15c902d62cb85910982162c0e982671cd900be01785d715d22b8c54c80010f4d00be29086cd005e3e12054cad3016a29a2017c6d5015201bc00084c70b16182422b85dd0cae00ba054cae501522bac2eb86d515d62c7c2cc84990d4e386c0f7806300c2382a0fec6d5164107de36a8b1e83df012c1918521098e07ba054caeb0bae1b54000804b064614cc2cc8521098e2c7c15980a903da07be0e98f6483db16647048d7282672b8405c8ad2820f0acc1e3410580960c8c2988521078a13045ba8af510da20cc0c8881e81532cec5a087a71541023e33a8af1037a2bca03cc67915c501ae025836906d62d9a023c04b064609da017c04b06462aa453f8822800300bc0008045a0a214a42998ecf00c602f484b821c805f000402583230b321484263802f0706011c0358079008a1704876808f0bb2175413a8d6f1ec9023e000804700d601e42e090ed1a7101e6017806f15c9011e017806b0572011c309406b95ca130c2628001000a49a4294853100f2182403540798002001429480790baa003c8f7849b084a12741cf84c3098a49a402584c103de285c25484ab094a435450d8a1909ee2d8203cc4c3098a000400292690a5214c4035c61b248e276a017cae5000201ac0028079090e358c2e08133020e00bc02583230b321484263808f0bb209d488980631ec9023e000806b000a01e42438d630b8200bc2c585df020a2a9a035c079000201ac04785c121da2b92047c00100f201ac02583230a6214841e2802f008a023c776406b80f200bc00080a903da1764572804b0646166429084c7087e41cc0358f6504e902a60008079015204cc025832303da07dc75190f31d3907de21f8b1e83db000479d85290c36276a054c04b0646036c87681ec811f2b9421f808e80f300bc00085290b2e16642c884c3098e13142c5808900f2001472e84890572184c70f815512f2418405d818b077d01e602583230a62148403c82b915ca0f1458a804b064614c42908079078a000479d800f0a52186c0f784a904ad01e604480010b32130426380a900f207dc05484c3098a00049348089005e14a4263858b0bbe186c14890610e2240648a58ee68153000479d84c3098a49a429486130152276c72f862505cd07de2ec8a2f04f107b67518a9e8153184c017804b0646130426184c70b16177c22b916b20c2383438892e314a500be00085db070e175401781330152124421f8b7a805f00042cc84c1098600ba054c5210b5a3b648474045a0e62b92017c1fd01110006000802f14e600bc000804b064614c42cb84c10a42130c262858b008a178c8458e8100ca))) (q (q (ReplayFast.packedGroup 6 0x37bc07287e507320e6c07181ed06fe008c1229012805b13b41c38e55039e159c8e9845b00da17541bb85db000a119420c859b0b2616341e68459005a101c53680c721f616b4710849704ea0ab4359445b88ca3142016c58d005a0f9a1f2c2dd1fe50f3e2fa80be86ff16c44d2813886fb13dc075437786aa3ca21b0c2d70df2408a1afcd4f03ed0c36143830c8693036c1a442b5882a0e2c36c429580f61da20fdcf4d0c1d055e0078e8902ae0d7c29484190b6a17bc76c81fb016a433c76c81fb03b617bc27784871ce210642368549052a0ad433d435f915e16ac212815711562c6c01085dd09ea22ac44e85ab084a055c2f085dd06be076c14a8361163248d21b0c287056e213426d882886bf11c419f884d0ebe0bcc2588e4f10f20b0445441578c4a31cc455800f0c4a22bc0ab875f109a0d0442f904d0e9218bc1298828868302ac17b84cd20b602341a78e3882af055c31288ae82af0d0417081568683217c41481df056e22ac74488af0aba40f442643138c4a026a129c2f10a4108161b781250c6906368088fa88137026c67b411d8862105a088c3b30931026e2cb8c7506ee2c8c0888d89026e063465480d701362ff401e80bd14da058c532806d1b0a35ac6bf837f08c235dc87886c30cc6042c38f82051b15026e0c68ca90222362409b859718ea0ddc04d845908c235fc021837914ca44545c580ad001e12842538d8b09f610fc129409b813606340888d89023a0e0c1bf8379079d04762cb8c75031a32a406b81111b1204dc1bb8b23062601b48a280ad1b0a0f4c7d486491b161974086871f023a081661b8d65040a4032189c18d0b2e31d465480d7008601446bf83d50626197c1be8e811ac90c4e32586bf21ee436c2cf835f176506360888d89031a30dc8768d8a831b056c5fe818d1b0a0f4c792815d1ad604446c481370b2e31d41bb811b01a6300c6bf804306f2299488a8bb321ee1924329865d021a042c22c8d651bea160c2129116831b05740ad81111b1204dc1bb80cb07060f92088c59718ea11741a08ca902b62ff4088812f186e1c7c381865f1b0a192c33884631765044686083d9068232a42cb8c7508ba047c01b8377062604440bc86cf22d229cc0568bb3084a3614012818c8683165c63a845d036a36142cb8c7501ae1dac32d8651019604ec23a90c114e60d0461b8fd11b16496c0e0c3b31a8d06d622e84b7184d0446026815d0b2e31d422e811f062606d41b081110cc61b945398fed090506d618991690b2e1bfc6a281c1036a36346ad80411a46361425b9263001d0c4e0ae815b17fa165c63a8377186e034c3818d8501960c4c1f2cd8304310df62cb8c75023a11840864377a0ea33da1afcd85142235da1a0c3e504a50c4e61b835f07060df41bb8d891aee496c6bf812306260f5422d83410d7a194407a86ed049602222cbc15f17fa04a40bc8597186e056465480ad0186032c5d982531b0a0f4c87c92851f52362c6bb839f09321924212843d0ca636240918fc28b2f056465480d90252362c806867f088e36246bb815f06d62ff40bc8a73018636145d983d3074612dc310459184be07da2c5caf7013d07260e381c88b0f03a48e3446380d20f968448d8a86bb3c941ae43cb83723e22081c2d3059a1df4420404f800a178a016c46508c6107c21085930912122c1e58005090e11641e683e50a4a14dc1c986110f4a125c6e38d8b1b8236ec6428c53005a02e42cf802b0d86161c0d9804f023604746308d990522040a2c3c03d064202f469c457f8ade15a413e4539870e01b40ed924a87c70f8c38f4533807e3b7a298d10716fe122423845298a52022444445298a522644314888913fe14c45068a0b11ee1f3c25784b11e9227f44ec87311bae0b043898a068a6314a473089908a5347c45068963141240943a186a111121e644ff405d845a01748f888ea80bb08b440f822d00ba234417882bd118e2af40a088e280bb14a428c822d103e14c404488e90be608fc46382f300ba13bc4704531845a207c04482e1045a207c8ce80888a5312a4293c459001d148615d8fe68a3314648f889c68a33270c25289c089df16bc20c813889a30bc44e643f387e60fec1fb89b68997097c263c439088113162cd84391c3d0ed612f813887570ed41d5819e8987219c177885689831fe434d8022854f0bc415344bba04a254225cce0104ce47da130c2ef04c10ad612d8e0081cf161c15a40018002039a0d1c0010345127e00084b888970004225412b800204aa1adc00106b512160008d588493000412443bb80020eea018c0010061115e0008f0c888300042e642038002080a21dc00119e9104e00091e6880b000480a43c5800247ea1dfc0011ce90da60008cd08693000491042b980022ae2156c00114e909560008254850b000414242a980021e0a13dc0010fa509de000827a84df0004432426d8002450a12bc001087508ee00087b080f7000403d40e9800203a2114c00121d5088e000826c840b000489042018002389a0fec00120c507de0008f7e83e300047cb41ef80023872071c00101c507b6000901683c7000422041d9800233020e9c0011c55067e0008538827300042ce413388a24ae471e4131905e379c42141078b6208fc0ec41058ad60812046d05b011903ee2c782a91da902d600081311e321742054c2f11089) (ReplayFast.packedGroup 6 0x326c90181d115063a7c24a81e5018a030c313826b17b9079628192d683a3018407e85410125031e2a985b90666326c74f83930792399c0638093070a4b5c00c848f23ca03f422741a588b211ea0c6c1d103d9061e18a913d09a64444275818707ae067a0abc1cb03d9029e1ea818c811b15ec11a406da3e2213445588af0aba01b442f81570b861602036c8291156398400388ae80b7209c00388a480a7128443b400780a6079402d84f5000e1d24317806d09da094c046885880db01b400387490c5e094c4cf82f7014d01b600387490c5e1d1c37987430e1a094c02d84f70aba390c1f8862b0dd207940369163034a216441a85f3047e46748ec81f705c221dc15b813b10e6143444041a58156398c8ed83e722a214d419f84e7034a1144430883106be07e2036c0070e9218bc3a386f304a6016c27b84df0aba390c1f881e509ea211c0558845109e454453c8450800f079402d902500da0bc442380ab0582211442885f308a238f41a084f7039639f411a90fd23020c64427800708d245ca036ce57204a079422c806c847308fc0fb41e5879a185c63940a780b613d44289163107a16c48ba82b70586013a046c2f7099a0794793901f06a606bc0468023028e029c08389950846163c6e88f09009d016e2a1822d00b61c5c6eb9025047212c442542398a8608b402d87171bae409438d870b002a157411c8849095e212a11cc8470582211442884510b7e1392036c06d108e0b04428415782ae22b2019c033116d08de44b82cf10b6226411c823710910b3e0298e89113508e629f8688846f102c75b882482632aac046406da04a2122029c617112500ce4528053006604c40368555091a165c29e84bd046e02242518156846f257c4fa888304720a242e282cf0c7501b60298131006613242aa8569092e1ea42f785550ad207940cf84cd00d904c62be8328806715f419482d90a8a00cc2cb853d046e04ec16d813111e50b6e09d854503220b6c6f385b30e6e0e34348895f047249ec44142378b2e0b642cc84cf09ea26542c782370f820a1c9584131a3761bbc39d813085b3022446040338b2e14f420a84c9128a12f42f5803314ba245c4bf823905b2296c5588e9723510b6648b8415097a17ac16c84f51ef21bf482182c114590b6611c8917082a17ac2768a2d0b8e0b6446040338bd6132429e8945082a165c029853b1bce1cdc39c8ead0b3a133c27a859f149625dc27680331449167e2f584c90a7a251420a859700a614ec6f387370e723ab42ce84cf09ea0b6c0c88fb112f613b4250896a8b3b2ac47c8897c8a77123429d8415099225142f588cf02621cdc0198f9111fe0b0448841319e2e04c22ccc089105d165e04488428afb022442188bf105e0644318885686530224433405380a6169c044889110e220bc0c883290e0e1a5c16691ac80a724cc2cb892909922514029857d1291165e49489331286128c49884c9128a0c941c58477127212dc3cb84f509da251c27b89488afb250c1fd89288a7b022444842b581122282155c2ab056914e60ed86ba8a6733fc25b8cfc8a0b4a245a944e38112224a00ac55d002907e619f910703f2138a0ccc50503323f22185c539140a280447a855d0a66263c17882bb03be0c2a29cce89140614cc4c782bf14021f7c398840b12c23adc47a45338a6639845024533910e0bdc2668089233a476417089610a6627ec254800e8a670bcc44384590112092c24d8d190cfe056462683e318f500b61aa802c86ff063c2dd4299847a0a62006c00d06fd14860068538868300341a044c1801a1302046c00d011904160068104820f00340834251801a0942285c00d1a4507a600681e88643003419044fb801a19a21fcc00d07f105560068154831300340c444db801a45f226bc00d1c71125e006877685830034160446f801a1e4a231c00d0a15116e00689ac883b003436743e1801a446a1ecc00d0fa10dde0068884863f0034399430d801a21f217cc00d10e90bb60068810856b003440742ad801a0c7a142c00d100907b600687fe8203003438e40e7801a1fe2036c00d0fdd0146006841c804700340114043801a01b201fc5f103ee126a01ec2bd05a6234a009c5c919dd0036006800f002600f4021805107ce003401f87c507ee0f645f7403f807a010c02883e70942129c3e34013807a010c02883e7001a1f8c3e584a7001e0036009803d007e0f64237800d011214cc18c81010bb22c6c94e400d87b2003202bc0e71a710146028928f00ae10341c98043248d073e1428e1e820311bc72e857d0b36387a072ccc7191d015629e924480a7151c15a40418e2e48e200ac5850e2e1d12009c05300a205e43a980e50ece170c3a681ed039e0bb43b09025045a150c8b187491c921d4431784f504a6353c18685b100821d8c0298013002a015440d8275020206748368551088e135a0f6c74d0ea607b43ab81cf1d6e38dc3a482fd0ea61d9c812876083db073c020876300a6014402a805705f60b843b387530e9a1d3c8b18760839f014c0288179230501060f687570eb6073c3b3804108a212c43ac41ed8ec2073c3b3855d07c21d320e7c05300a205e4072c041007a15b417c800d80a6014401e803f00aa015c006816e81c7157c91d402d8ace474c27683871caa073c0169135025a01b42e785d506ee121c8b9840714da)) (q (ReplayFast.packedGroup 6 0xa74001919705023194094804d00af03b404381790f09000e04380ed02a20a943c2814b1d02021c3c280af0192032c2c191b50496099c64e81bd03e6000c1198cc50bae333a026c0c90d45012652c84591c4500ee3c281c3037a465c7f48c9c803f2ec45e38303176d002668a803b001230040578bc30166369c0378daa801300ec02480ad013a36a40048c79003e01340ad807721e632e42fc8dab0772442c6d39207096e06aa026c03b013a002463c801f18922f0c05b8da70bf2056c65c8c871b562dbc2128111240d00ee04e8da90076013425b8da6809b00ec04e8da9001231e400f8c4901a6046c2fc876b1a2a36ac32d8663019601d432886e5090202746d4800918f2007c62480d3023611e402680f48077149c036809d1b52002463c801f1892034c08d804d00ae02440d9803b08fa1b7c32880f70496447c68a409180da013404e8da9001231e400f8c490236009c0ca405780da013404e8da9001231e400f8c490236009c01b86e31b2202746d4800918f2007c624811b01763684903847d0dba1b7c32c86510f660a2c805404d813a36a40048c79003e3124069811b009a0dbc1b5837306ca02446d38da11b5a368c02b850b1b22028408786610d3a029c762828e814f437c1db83b3063502860048c79168a0a0c0c38d5e813b002463c80a7197200ec04e8da7003e3124069811b1a2a02c404480f516de42c4327865508c2191432c8da306f202846c8810b0506367c6af816302ae0d7460040b1801231e401d809d1b4e007c624824b129e0f8c327865508b2118432c8da3218a0de40508d9109fe0a0c06340a7807602746d3801f1892002463c8d1502b605746008d9f0166300c6d1837901620224125894f0c9e195432c85e9014d02c600f8c49001231e404e8da7007634540ad8c010166300c6d1837902ba367c069811b01ea42c432a8281014f3644050c00918f2007c624811b004e00dc08085db013636b405c8371072d00ee2128dab007601ca04ed1451a29007e68a80a71a2a028465c80b1015a02f4600922f014232e405880ad1a2a02f4600809d1b52002463c80d70ed6432c68a80b101862f0c00f80a1197202b4064809b017a3004012809d1b520dbc06883cd07a2368c78f8da1074601941ab83110c921ae41938477001d03460048c7901ae3ea4324865d22b643440e281b71b4636b4063ce231abd02c685d8d14814336ac06d8d15003e40346d484b7001d007e68a80b1003e02748b4912f178610940048c791b52047c6d0845902b6300405380af096e0f4c05040b1803e368404e8da906d6002463c811f08b232e406b876b0cc61b94241809d1b52345425b80a6813b109c04e40a794e6369a04ecb4504f5007e6d584471a2a2d1433f801f002e037c006829a80e72c6424d40098012345201dc5ab0935002601d8da700120f4c0af8c0080132d1404e8159197203640048da90076369c1b784b700e611640af8c0101663ea432486b50dc236ac33f844920b2111c2128da108fa43fc0928da31b22097c0fe409d801236a401d8da706de12dc624809d02be30041e981591972321c310839f1f3502760048da90076369c03cc4b700d900ee03980091b52032c0ac8cb900f236ac08b867f189201d409180d50a52027407a86530076069c5e1409d80de321a03cca7300e610940ac8cb9001236a46248079024603546d5809d01ea01b432980a68077057c01d40a782b232e4844815f178600ee01d8c00813b422464340758382481a01dc0750c92199487b84a3028500260398117018e0e0c4ef8159197201cc23384590252057c0b08c011b3e067c0048c49201a36aa004cc0100ea032c1c18da301da00ec04d80b1013a002432483670ca636b4285852103aa364404480f31a9900ee6d181d708de39343eb818d09e236446d68d5f1d8a09fc48c4009804e300403a81b30076027c0538649001218dc0908d9103b607346d683471abd031e0ac8cb900e6119c6d184591b4e0d8c0af8117180202cc86d8da5014e191c6d083110c8236ac8068fdf087a31245e18b0f237901ce094811902b232e40638bc300e603646248c8701a2057c0b08aab180202bc0aa419f879a0f547e58da282ab01b411b84a70942162a063c0c3025205e205dcd91037e35346c881b9038e357c5cd8dac81230d941b58da3062a3682017ce9f03a216e4199802f0b26114c1c385950a5617cc06384950aa6326c1c985db219e123c0f28043240602ec1f4910d065a0b9c70f402f83a2031c24a85531bd20e4c048806900c2068c0cb8155091e12cc0f484c5005e15ac0cf81eb05cd00be0d1809100d201841998155018e0744247802f092a189a0d1c5530b720ccc64d8de90726068a048c5530b720ccc64d8de9072602440d1c56f0345024619985531d3e16e464d809103cb0e1420380428123154c2dc833319363a7c90180910a061072048ce9f0a060ccc2a992031bd2065c0e880c7092a16e464d8e9f008602440f480510baa0da411d83c71a29074606384950aa616e41998c9b1d3e07441c28407008603f409781e50be60ba450f8ad883cb37a474f83850aa616e41998c9b080e010c07e81e51dc613bc27141e5872617c42b5849e83a3031c21f84390aa616e41998c9b1d3e37a490181d1150609ac13281e50be209242f041e58666031c6f485530b72) (ReplayFast.packedGroup 6 0x21c4003881e8247407c79381af13c904861338e3e818f0f1c063401d833a00745f1411f8b621c9c1f5845b02720e6c3da91ff001e0ab4073805103a637d424c811b1125007e4ef91451f46007a08dc211096e3b1a088c3e7069e16c4234811503fa0564006841d08b6044208cc25b09dd04461f5852f1da5043e03a8588821b16c412d8138820706bc01140fb893a00fc24d40d5811214bc1ce86670c12035407d823f1c5205a415940d581120e742f78103217a417c21c84470a9207dc242824104be475406a91f7222213a41bd81671bda0862081c5ef073a199c0ba852d0c0a080c0ba82150bde0e74333808902de040c085c25f098e46da081c39d0cce182422f84b71c3103ee06a80db02d2059475240d5873a199c30480f701aa03ec879903f217a085c0b840fb873a199c30480d5011218042f7817302de083c2b480fb0256164485e40d580be0ff406a814d096e324a07dc39d0cce182404480f700be180429980fb060a0aba07dc5ef20be42f409380270bc640fc223848523ee4a8404c40f78cce086c25b879a81eb17640e740f38a2e33aa071cf1d0a35037e1fd88f081bb268c251898c81b3045c2b784d7043e119c0f3830c81af25444a984a512a9014e253805280e315bc03840d5896e307a00fc0cb14e6007a068c2f310a5031e17380088153130c17980a8818310e405a40bf8112025205dc5b10bc502e62b78071098102de19c903f066d02ce0ea83e0816302c44f584a113c502c625384a31435016e053882f00b601b425191ff1041029e053805a815f13bc131829e80b722848f8805a813f22840038826807f125401f88a3104e153404f88a500da1c5439c86f31142209c11680e323fe21da01fc0b1013e02bc14b803f1a9e17cc277889b094201b2058ce61015d00fe8f8849505d600fc3be8627001100fe057803f0b5e125404f88c105d620b4081809500da411c17d81311102416c19688bd034222d411683f7225a064473c8d4a807f125404f88c1015e0a5c6a7803f1132411c2568880815f1254057809f23e22302057d1f1015e027c03684a3110502be04f80af23fe20ba057c09f015e0f3c42b40af805e027c05791ff116d02be04f8495078e3b24398840b1d6e47fc43340a7894a01b204fc06d094a029c04f861710ba209c2f98c73112600bc20c848709de227c11d80fb040e0252053c495105a001c45e409f80da125404f84a51145027e14b8495013e0f1c050c2f5047a170c54e409f80da1294425402f9d3200ba016c355005a11c204ac83f0122210c003881881233bcc31280bf17f101d604880750b62183c292851f0b6e17bc7448d3902ba3e6c0b083e513b6498c0f88f0e81233a242db85b10c1e147c29280751a720f94639407580ea34e203bc97513a228c415889a680eb16c430785b700ea48d417080768007056c0014077a0ea43f416e8db11b8e2b7438440758b6207ea012c0250591009e2c6802680e309b414a405784aa112a025c547009501362d783f8809316c40c54045872a199a01dd0770bed005e00b826e806b2d54163860a8053163c3e64025804a0b2c1638912804b236416f89ae803f3a0470f4003a1b2000c01d8c948007000c01a8d6d15ce007c1348f0101be03742208d38803f00d468080451a66049400f8ae702d631b406b804908ba0434697865f1742009427c8d29009a0e141068028809b03040b5840f081a0f341ef83ed04260eaa014cd3700520722024c1b518d90116001803515ce115c6b6403582c6007e00f8035000601140e689d4808b00d41048153007700ec001401f808a00d4104801e808b35b405e8e80803f0cbc00f814f1d1e367201ac003006a00ee0978b64806b02240018d6d19ca09a4680803504fe346201ac003011235b41388cdb04d234040df826315ce00d463690bd09de417a01ac24b01ae4332013c4190451000e3c2815f017a009c767821102c631340018471001e12dc74090c11d8e465c18191b5015641ba001c78502be02f400180271d9e08446068163189a3a0486081b5232e3b1c18183dd20de46d2013c78502be000c05e814b1d9e08445c7802702c60224125845d07c610a45e583751d0206d400f8ec707ba41ba013c00302961e1405e8ecf042204240b18471001e12dc0bc8e811d8e19dc00f40038f0a2e4c608815f18ca03b40438785017a000c0a581630112431414e824b0cc21a7402b8135232e0c0c0228ca70412327a001c0ed010e1e140a58003017a009c14e803518ca0a047409196806b03b4043800302be1e12013c1630f09000e07680870f0a052c5c2800302c2319401390f7006a08448a289dc806b052c07680870f0a000c0b08c6508ba052c07680870f0a0124001816118ca04d40a882a50df632745c280af0e3e197c7c68ccd0bae3c3a013c11b01da021c0248b85015e00d4324865d0e3e009c22e8210804f03b4043878502a20a940a58027228a3b1c74080c9236a176c01d91e11999012607680870f0a000c5c2814b232e01340b08c6500e219240248ecf042101c607680870ce22e12024c14b0506327c0578035010e03b4013865d13321c7c39480491999013604380ed0f0a032c76380c900c6465c0908003170a01c405780350296009c044816113ba319404a809f18063a9c3248a591b2613ac666400381da021c5c287850296)))) (q (q (q (ReplayFast.packedGroup 6 0x29c07383bb023203ac2b680fe823300cc2f783bb045a05042b7856d11da12ac48340e781ba08b405390d90232039c07584a523e22372073c033045a0af40a080e70695029e48088d723e2029a08ccd31045a046446b83f707f6234c8ed88d0823308b4019814101a2039e1fb83fb11da476c47140dd81ce00cc04380dd0b6238cc0ff8269023232640a091f1120e168c5ae40e781ba00cc07381ff0233021c0198e3304e2354a073c0eb010e00cc46b8e3303fe09a408c877081bb021c01985ef0752037407580e7024e35b409e84cb0bde029209ec0dd01d6039c09388d702320c02093c03311ae0ea4043860904d2054c08cc2fd01ff129446e40e780660ea404380e701ba08b44d380eb00660b4c545813f0f761edc113822b0752021c2f78b991ba607cc4c38cd7207e09ac4c990bd04f603fc63483431a1e11dc08c40eb91aa08b44d040dd8c4a00cc15e83a9010e033406e8905120e08c411780eb0c1209c41348135024e336a09ac5ef08ad049e68089050aba1de43ba8087049634cc093903d1195049e092850f03c205fc0c9866b024a19b43398633040a0dcc91940eb85e224142ae822f04621de43ba8033057a0ea4043824b1ada323c09e88cb047a170c3d0903d1f6e1ab438b8309050e0a34075824304ca3eec66b83c11a1e05fc27a8673040a48ca075c905045e08c43bc87750066034415e80870bde03d468780eb09de2d6a075c033057a0c2c85e84a908f2480463440dd8066034415e83a9010e17bc115822d044e1fc43f68a4101ba04f40758b991ba607cc4e58cd7207e09ac18590bd04f603fc2548c690686343c08cc479240103ae04380e78c1209c494d40dd9722323c0f9827119110346480822d146103365468032814f00cc0a082bd1216243404fcac11199024e2f7848704f5021e044803280f717bc04c80930aaa01ea029d1a7018a462c2aa8e7122d617942d680cc808317bc1a4403f8bde04642d6403380b6029c019806d007e0c2c448872f094621ca01fce89014e014c44d804110ce106401f8095032a09141238487117e2fe40738087208222ea043c0a7231a22dc2a887bc8083029c029889b083222942f5803f0b6a01b42f7829703be0b8c81f8871117e0e2c2a7822d17f2010480988ba807f029c02985ef1d12226c043803f015e40fa043ce89014e17bc029889b010e22e427740879d12029c438854f114a0e2c029889b083217ac036822d17f2021c0ef80411176121c82040879d12029c2f7805306be226a02ac2bb05e21402025c1df0aba0aec2c280150d0213d4075403380aa00cc03680870c4a027c2d5804b094a22fc433822d03be0aec2518883072602a442b82990d4a102c37986ad060e0a1c2f184f50a12398a02ac0870c4a027c036804b0aaa129425180548067021c312809f00da129402980870c4a052c06885ef084a09ec00285d91036050c04a804b0aaa1e2c2ea85ab117e00cc42b822d065a3bdc1448131075e080c6b040d1810e17bc212827b00a618940a580050bb2206c04a85a90286175423a806d013e105425288bf0066219c77b8e3f03be0c8c0c7842b0d0a16ea043c08723e2012c2aa85ab0c220b8c02982370b5a0a4c00285dd03b631cc1c981e51cc5021e02585550b5618447ba80870b5a187452a858305ee00142d585dd03b608d404d822d01a2346a043c0531f06052a02ac48d1105012e02588a1045a012c04380dd17f2049c02a872f1346157491c81350e2d0156025808701ba014c5fc81270e5e0e841fd8a1d00aa28e40cf8970824f260c39782bb139a134428040eb86fe38fa06ec9c9133a28c41d08e891469021e7c1804b013d015602a8a3d09da13d42b8851301d5012e093806d0342129402580dd16b2021c45f40ed801a10842314087845a22ec1fd854f071617ac2ad837d008215e40ee81df0e321ba436391b109460e9c1d2813b010e0c8c07682e11ebd03b62f789ab131a47dc1cc8769032e0bb400640dd83421094312849900e9012e0d0842501ba17fc0d080dd047e0b84093806d094a16c42128b59034e0be409d91b10dd61b5c45b804b085e063c076875481bb049c03684a500a6068c06e899b12d628ac0ef8eb70d4a067c28e8a2881bb049c03681a1034612942d88425034e22dc25180dd136225f44fc8eb709da155c35240dd864a128c2a7838b07f603ac1d284f50d8a13b420580dd1d6e257a0d3c5510655068e3128564834301b425281a11d1222fa0d0c42503423a2401941a1a3e201b4093854f071608b404a8857028606843588289061d049e744812683431a0c364824b07f615d41d285150ab2156c1918ac7122247dc166837e833f0aec0ef822d1cd618c4352818f0de638fc27a870480a701b422c889323fe014a068c0d1117d049e093886e833b15bc1e2401183a6004409c41958bde16ac09c415182a2337c2708d0a832327e425289ea831b0fcc252808a8317489439289750742255a0c3c12f217a45a45a44175896e361a0b8cec70c124a320b5c25b05c905a63b282bb01bf17b406f88df07ee239a0abc2bb0abe0fdc1168fd91c85052e44b814b113505567348e62825b04b4202414f8b6218542aa8408829b0a9c6f240418ab612fc020410f8c4a043a02ac4f70e6a1b0402a414b800e20920a1c2d3059a025204fc09f114904d66eb84ba824f) (ReplayFast.packedGroup 6 0x39a47e2821f02ce498c28d40298026036c0a4802900fe006c04183ea8053021c00680750026006c02086070aaa00540a7818d1a5d006e00980db0292020c6118087001a00542d8851f0c2a04d42b7839d010e16c428f861504c617bc34684091f8a095c1e4400d803600d481f800d0052004c30280410066036c0a48fbb002a17bc06a8071081100d62f78029006600340438013021616c406d8fbb0bc600d412486050082052403f8081002a1dcc24c8fc5009601a46e881ef01aa06243464035802610e424c804b082d00a600d8013001a036c7dd80870b6201cc21c80870b6217bc2ee80b50bc1006e009800d01b63eec04385b10c1243842f0400d8026021c2d885ef0b0e00a401f89db001a00540438033006a006c02f8ceb1c9a4602006c0130052047404385ef00661dcc01f800d00e21814291403f8052183400980870b6217bc07481490bde01c44ed40318026021c2d885ef033500a600980870b6217bc01480310c1a18241e285dd0bc200fc0ed8499008e0ecc7fc84b90ad2141a023c031005218243338014806300c401480130066021c2d885ef0b0e00547ff80470aaa125474883c50ad210dc235859b1c3e09dc15c85d71eca0ecc02c4047806217bc04385b10066004c2c38015093206342048b130fd63802018c013010e16c42f780e9029201fc63e8fff006212640aa926302ce0362018c013010e16c42f780e90292155403840298026021c2d885ef01d205247ff8005090e009c2ea84990c0a1764139802907663d940388fe48053021c00280130b6217bc01983c5004e17641398e2f0b0e09342ea8aff091203a40a4807f002a1dcc01880b703320c8402380cf041e15a42bf8b07029a0bfc5cc8c190946054425289f4802b00cc00987731ffe021c2d885ef001e03a42c3814900fe00540148555078a013c029860900962e548ac8e4d041e082c11a80710ad2460458380ad06b21fac30c8bf705a6337c03785d50bb22bfc126827f173230640a8897280df1a54019800f08b2021c2358d0f0f1e166c1b78e1f0dc6175c0dd8afe809712543048013010e16c42f78555078a161c07487731f76042c85e85e3009600c47ea808a80a7155404385b10bde03a426d806f08aa33ca027c5ef00e20344053822d0542293a025d13d08e100a600a8013010e16c42f7800f0b0e3ffc027849900de014c2eb8029217a012c836928101173e8c13a404b8026013c0148fc5002a003c2f780870b62161c24c806f00a61dcc3038271078a13642b490768053005402780330026003c2f780870b62161c24c806f00a6175c07481490ee63ffc58082b70c0e0f142ac802901ba1024697808b01be1d9402583ee8053003c04385ef250209e42cd846b09d20dec014406f806600140498b0080a7004c3b980530a52126404385b10bde178c052878080a7126404385b1237a0cec2f1812120d9013e00780870b6217bc24384ef083211ac02791d504be097476a8e3f0cf5013e009800f090e1dcc04385b10bde013c0578f1d20da40b2027c013001e121c20c846b06f600542f780870b6203a40a487730c0a0f14274802980e20d6200ac013001e1dcc04385b10bde01d401385dd0bc2005473884ef018205ac0148e01205900560438013001e16c401385dd09ea01d42f780e9029204ec24c8555078a1564023808700ea00cc2d88073056e14a400a89f3121a28d44d4897703be0982023c55501b9005604380750b6201cc15b83ef008e12c404380750b6201cc15b84990aaa005404f88d6802b17bc00a80711311011e4ce8901002a28c2013c08700ea16c4002848700e5006e66a822d0a09004e009804f004e17bc02382a90035011e0198d6d0f1615548d3401b8026013c0138dd10bde0804009804f004e011c00d9159006640fc8d38ff701ed011e04385b10bde18940878073087210fc1da86b68037004c02780271ba2021c00780450126006c12f82e4804f021c0198b891c9a1bd200dc01b0c0a013c0098dd1010e16c401985ef004e01141148093090a097c8ea903f088e115426e918b234e4a843cd82c101161d9406f81690315006e0278013006635b400d8046809f01bc00980870b6200cc2f780530f0a03148b5808d23164754027812d1be1014e0378013006618240298e3280df004c6e8808704c6011482f8df0808b17bc01381948027011404d80cd008a01bc01985ef07b60abc009801b0552011401983db013601bc15780130036436404b8495217a05ba04bc605010e17bc04c8a81082610e42658447010e16c42f785e3090a13742b492a08037021c2d8878b20da147c2aa807b012e2a04032801b016e038c243800e80270114037801281bb17bc038401380660abc1ed80f30126004a037c0450625004e679806f002503363048cf2808b037407380331f160114066806f01ca467c0a080d101fe00243068e8900663e2c86c85ef01d503fe06e80e7006603347c5804501ca0504068919f00de43642f786051d1203ae520896f0e4a15642b1841323b60642066c0e7019a3a244d840cd81ce05f44d3404581ce021c03a80451342269c31284a51361011604380750066039c06e8f8b0bde03ac06689050c4a2904688896f09521c9450d8559000a0eec02240eb819a28c2073c0dd01ce32645458c95060a01bc64685d7192d039e11680dd0bde)) (q (ReplayFast.packedGroup 6 0x174c04e80051d02019406590e907ce1c9c18e40699d0229542d882b7026e01940ae80130be608fc09c82b306ee0aac24840418076002201fc2cb01410036023823b001900f60068008807700ec16882d7056e467404a403b85ae000600180490002007401f91ff007a01b401d82ef02ae010202dc06900c2122c1284001803a0afc023806f0002016c1168d671ba238b4688406f80de01b48ff887f09462282037c047003a0afc03880a900dd01c600182fd009101be0008d9c803b06a40364019914a01244838019003a3dac0018d39001a01bc01a4019948208b400c406f948208b404d8dd10be608fc277801d05aa1c541b0873d23b218bc4b890f5061e0a04637405f802a34e202bc00500be373200cd1fd0135005e85d80171bea10d42ea85cb017a032c03287910e4e04e40e9804907ce04146f080191cdd005e037843f2176030c0658443078611140648057130a2df422b83bf001207d440f88d10596005a037cdf52175019e058878880bf017c69c80670a1612dc6e3406780b2042476e405f80b204241d685dc80b334e4642811508b205640b0815f0c3e3a1402c81071b9a333c6d88c071b8e12dc1b683d30c9a1aac25a82f305e2035a02ccc85022a3a140448dcd00f2371a02ac5e10a161772029c23b083200d2003c0070081000600080fa804b0004012404f80020d12025c001247d01260008626808f0004173404580022932020c001105900fe0008854807b0004440403b800222f201ac001093500ce0008a5080630004460402d800225fa014c0011459009e00089b2804700044fb401f8002297200ec0011485006e0008a3e802f0004474401580021272009c001078d003600082ea8007031c000c0870c523a24000800302c605740b08015001a41d486080870b6217bc93181f1002604dc7ef8027000a17642ea80f504e600742cd8243048215448368ef708e602e424c831506b21a2c27d4013803600cc0008003010e16c400a85ef02c2498c0f8816302ba003483a90c108da104420f80131dae45440388e6323b603b488490e70932046c01d852902da01da009c015000200cc001816108da107c04385b10bde498c0f8815d08e23e8c00b801b02c6003483a90fd00d615a4011801303ce1a2c042849902361494027401b802a0004001816302c20034860801b1f363f7c00991db0ad23b5a00dc0870b6200542f780010066000c0b0926303e2058c0ae800d20ea43f4860801f04b22f7c5c191530c9a1b4c00d802907ce45442b78e6323b60d3c076804921ce12646b881750fc21002014c01b010e16c400a85ef000200cc001816124c607c483a90fd02ba00340b1801f218200f428880051dae01ac03e401b810e16c400a85ef000200cc001816124c607c4006907521fa057412c8163003e1a2c3b48531093206343f089b88007000483a90fd010e16c42f7800302b63ffc01640038066000483a90c1002a006c00190fd24c6061c04381771692436405e8293091609447d18e1f0c1246d2001c01b002a0004043803121b202f40ad81791d023b3c0978fa31c3e00a400080330c12000a018c001003605dc7ff907521fa021c2d885ef005b03a40a480810fe900a62268032803f09641e98bde803700cc0009075218204a420e8179002a045c0ac800d21fa021c2d88e890036007c014802d032a1044232841f006200640c08dff04f200d42eb860908fe0f0c08d852900ee03c401f8bad0ae603ba01fc033000241d48608129083a005400685ef02be021c08881590e123b1a01ac035010e00540168195083e00a40198001022e006c83a90fd025205e401880191bfe11942f785b103fa3a24860841d001a05640b88033000241d48608129083a005400685ef02be021c0888159035a15dc25b84f2806b006c019800120ea4304094841d02b20cd2018c77b05d900b60148001025205e400a811720ea43f4043824116e638c4051812313ca340c2ea80268053000483a815f21fa086200fc015000241d400685ef02be430404381110b620a7c35485490832121c76a849506a6381c1d88561044638fa00dc015000241d4860812902be021c87e8093030e01142a4824104be47548888218802b006c00a8001001a41d487e90c1010e058c00d83e70ade398c6be80130a6e01ac10e811f1c463a0476780ba80373a244ed40158002003483a90fd243d004e061807a801b00040658e8105ba155483a90c113be29cc8a289bd010e16c42f7800d002600b47d1846d08e2178c00f850704f2107c89e860909aa0eec3df4013800243044de91ff001e182c66a85050f5a01544b584a112e1003600080cb1d0245147b940019d12004c04385b10bde161c019800d0026021c03a801b1ffe1dcc00a80011602181c01880870b6217bc1ce800524d2276c074808e8003021c00680750066006c00991931602181c01a802919e639e48c0856f000215ea01ac0ab02ca13e40c1803480530894043800d00ea00cc00d801323262c0430387731ffe17bc014816700ce02040388fe50fe900a601980132326006c006808700ea2c0430380310ee63ffc0148fe5044206c46368bf3010e01d467287a31a02176401ac47113b500a6043800d00ea00cc00d801323262c0430385b10bde067200dc087001a01d400980db0292020403f801b0082155430380290d0e) (ReplayFast.packedGroup 5 0x1c0008e611125001e0008007005600c420c823b003500c60158031006a015c0364031800e00ac02040078122001c018402b80560002012d1c3004a1142017d1f1009100760308063062a00bc26981e5205a441c27e8425034a0072017c31507023c7c13e913d22aa0ecc8d0829f20c900960128e1080573984024402586a2040a011c2f700e1007e01d872b01f21dba00ed10d0e5a3be2004c0490011006e3be803c802347c4008801f003614a42528a128037006c00e841904760124001401d811222fc044806d094a004200dc02323fe019a008c01d00222684730801b00471414007401192de0044398840b1d6e241200dc01b003e0c2c20c823b0569006e8f889a112de006c520803f1141004600f830b00363b242a58a370022272a00fc0230036007c2d091f1004a290401d82f10bf61cc46eb84ab1cae27ac80c82c10a09009600f91f10a0a105400f91f10046006c2d085e7007612942fd8737094627e4160833d1475008e00d803b0046007c01289a123fe128c4c540259cc2008e011813b0036168402485fb00121cdc398802b1bae007c28291d9132a163c2cd802f094a0092017c049003616842f38a4112fa252420a8f91000a168c80c846d0bba0d342c185388057093c00f40238036007c2d080230bf61cc46eb91f114824a24012c4ab13d625bc16092871475008e00d801f0b42008c2fd87310dce128c8c284a5071239844fc8e3d1cc618b42284023803e12948f889b0803f006c036890b1dfa1cc46eb800f23e2293c51884b113e20b044ba92871491007601d801a802300440178066802300442f982390666044c8674011803e10641998de90b72433c00885f10036022405f801d10a60b1445f401f88320ccc6f4801f090a433a00fc3330aa600940c28de91c0611646f48e9f03aa0ccc2128487219e0cc407e826b04e2010c5938b37167a2c14056802b024a0dac01c83ca8037006c00f80230946011200fd1ff0096007a026d14500a21764026800514aa0f64001404d801e176c2ec8be70d3e0404027804d0a3201a402e84a913ad017602e809a809b04dc03585d90006013c2e985d90bb601440378fdf20ea013421d801508662612037c131083608ec52a404f826e01ac03785d90bb6014434f810120ea3a047ef804f017a3c0a037c5d917ce10b408080511d023f7c02780bd1c76000a035cdf502f101a62ec861f00a301a40b180510bb2176c04e80051fbe3a0406580c921d237d42c18a1504ce04340f1843108050146037806902c604dc2ec85d30bb60c5c871809d09da040424887e90b06032c2b3872707d60d6c1cd806b00a101be03481630bb2))) (q (q (ReplayFast.packedGroup 4 0x5ca001c0090c2e012400180051a720574828804d1a25001600280090c2e01240018d38800b002430b80490112000c2d8800500aa05646308dcd190a1c0c6e34003806a000c218800d801a001a001c0090c2e0124044800702d6000c2d880050bba178400a866f0526004c0f289da8027000c04485b10012185c02485e1000e00140b585dd0cde00540078aed03b2199c0ae815b2182483414280e0800702242d880090c2e012400280070042016c2d185dd0522002c01a86030005002e22c829f00ae318402c8dcd0a52034c54b871f241e0d941b78663063e37046e386e5003900260038017000e00140098049004a022400c8009056e1f7c39886e70e721a0c01084590276180c11d814700a61044176801f00b23184249817b006e034c38f8391071e002a012c025005a04ec15b80890b62168c14383090d5e1a8434980270546014c6d84025805a00cc17780270112014c02b40138026006c01980290942006200dce610011004e0038013002f39840234013801e001c024853f056e17f4398840b0276006425184a112d6279c349899b028a051c2288e3d0266072c87e918100ca017c1c98024800b001c8708005001239840248edb001900260238006800b43b40038005002e00bc69c4007800e02248ce8012800f47c400440018022) (ReplayFast.packedGroup 2 0x176c1ff83f5193231bc66e8d35184a496401b81bd1019001600380030112003400d8049001600243908edb070e09542188b8b000a38ca005c59b00161c8476d82551a723c3c0598278801709a469c920d1e1d0026006801b011216c40038021083200d402485a300b63f8c13482910015001600190d90046)) (q (ReplayFast.packedGroup 1 0x3c0068593003602242d8824b0006001c024800b002a001413482670256004c9068e81009a032c0d684b72519004e71983bd077245ac7068d310136) (ReplayFast.packedGroup 0 0x80110012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26012 : (runProg 6 (evenMask 217) (s26012,get4 s26012 0) p26012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h79 h86 h87 h91 h96 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26012 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4672 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,(R (R Z5764 u109 109) u120 120),Z1102,Z1102⟩,⟨Z2052,(R Z7000 u64 64),Z2052,Z2052⟩,Z3196⟩,⟨⟨(R u65 Z218 65),(R Z4857 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1347,Z6030,Z1347,Z1347⟩,⟨(R Z2266 u60 60),(R Z7282 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3527⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5165 u86 86) u109 109) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1608 32),Z6406,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u124 Z2701 124),(R (R Z7440 u16 16) u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3778⟩,⟨⟨(R u65 Z840 65),Z5521,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R Z6716 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2918 57),(R Z7674 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4175 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4757 u78 78) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1180 87),(R (R Z5798 u112 112) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u121 Z2125 121),(R (R Z7078 u16 16) u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R (R Z4879 u78 78) u109 109) u120 120),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1474,Z6130,Z1474,Z1474⟩,⟨(R u47 Z2402 47),Z7333,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3591⟩,⟨⟨(R u4 Z560 4),Z5339,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1706,(R Z6490 u64 64),Z1706,Z1706⟩,⟨(R u117 Z2738 117),(R (R Z7464 u16 16) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3833⟩,⟨⟨(R Z915 u86 86),(R (R Z5562 u109 109) u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1928,(R (R Z6789 u16 16) u46 46),Z1928,Z1928⟩,⟨(R u57 Z2952 57),(R Z7747 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4797 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z5834 u109 109) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2176,Z7128,Z2176,Z2176⟩,Z3373⟩,⟨⟨(R u68 Z367 68),(R Z4903 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1505,Z6246,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7373 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩,⟨⟨Z609,(R (R Z5399 u112 112) u120 120),Z609,Z609⟩,⟨Z1787,Z6562,Z1787,Z1787⟩,⟨(R u53 Z2756 53),(R Z7508 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3881⟩,⟨⟨(R u4 Z986 4),(R Z5672 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,(R Z6844 u46 46),Z1971,Z1971⟩,⟨(R u57 Z3011 57),(R (R Z7829 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4820 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1319,Z5954,Z1319,Z1319⟩,⟨(R u47 Z2207 47),(R (R Z7169 u46 46) u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3428⟩,⟨⟨(R u65 Z424 65),(R Z5128 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1533,(R Z6326 u16 16),Z1533,Z1533⟩,⟨Z2623,(R Z7416 u16 16),Z2623,Z2623⟩,Z3727⟩,⟨⟨(R u79 Z737 79),(R (R Z5465 u91 91) u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1822 4),Z6646,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),Z7633,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R u53 Z1041 53),Z5720,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2016,Z6894,Z2016,Z2016⟩,(R u124 (R Z3101 u123 123) 124),(R Z4606 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1161 87),(R (R Z5770 u112 112) u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7036 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3200⟩,⟨⟨Z248,(R (R Z4861 u78 78) u112 112),Z248,Z248⟩,⟨(R u32 Z1395 32),Z6050,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2276 124),(R Z7293 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3547⟩,⟨⟨Z493,(R (R Z5172 u86 86) u112 112),Z493,Z493⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z6426,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z7445 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R Z5535 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6733 u16 16),Z1871,Z1871⟩,⟨(R u57 Z2929 57),(R Z7681 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1195,Z5806,Z1195,Z1195⟩,⟨Z2151,Z7085,Z2151,Z2151⟩,Z3323⟩,⟨⟨(R u79 Z322 79),(R (R Z4884 u78 78) u112 112),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1481,(R Z6166 u64 64),Z1481,Z1481⟩,⟨(R u47 Z2407 47),(R Z7342 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3596⟩,⟨⟨(R u68 Z577 68),Z5362,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,Z6502,Z1735,Z1735⟩,⟨(R u117 Z2742 117),(R (R Z7470 u16 16) u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3854⟩,⟨⟨(R Z940 u23 23),(R Z5571 u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1949 u46 46),(R Z6805 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7762 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4804 u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1282 u91 91),(R (R Z5843 u112 112) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2181,(R Z7136 u64 64),Z2181,Z2181⟩,Z3385⟩,⟨⟨(R u68 Z377 68),(R (R Z5091 u86 86) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1509,Z6274,Z1509,Z1509⟩,⟨Z2560,(R Z7388 u46 46),Z2560,Z2560⟩,Z3675⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5414 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1796,Z6578,Z1796,Z1796⟩,⟨(R u53 Z2760 53),Z7520,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3886⟩,⟨⟨(R u68 Z999 68),(R (R Z5680 u109 109) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,(R Z6855 u64 64),Z1975,Z1975⟩,⟨(R u124 Z3089 124),(R Z7842 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩,(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4838 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1326,(R Z5970 u16 16),Z1326,Z1326⟩,⟨Z2230,(R Z7192 u16 16),Z2230,Z2230⟩,Z3456⟩,⟨⟨(R u65 Z431 65),(R Z5136 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z6342 u16 16),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2645,(R Z7423 u16 16),Z2645,Z2645⟩,Z3735⟩,⟨⟨(R u79 Z745 79),(R (R Z5474 u91 91) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1831 4),(R Z6658 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7651 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5725 u109 109) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,(R Z6928 u46 46),Z2026,Z2026⟩,(R u57 (R u53 Z3116 53) 57),(R Z4626 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4714 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1165 87),Z5782,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2083,(R Z7064 u46 46),Z2083,Z2083⟩,Z3206⟩,⟨⟨Z258,(R Z4867 u78 78),Z258,Z258⟩,⟨(R u124 Z1435 124),Z6070,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2290 u112 112),(R Z7301 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3566⟩,⟨⟨(R Z518 u15 15),(R Z5186 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1659,Z6450,Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R (R Z7449 u16 16) u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3801⟩,⟨⟨Z882,(R Z5544 u112 112),Z882,Z882⟩,⟨(R u53 Z1891 53),(R Z6764 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2939 121),(R Z7696 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2163,Z7109,Z2163,Z2163⟩,Z3341⟩,⟨⟨(R u4 Z340 4),(R Z4889 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1497,Z6186,Z1497,Z1497⟩,⟨(R u47 Z2415 47),Z7353,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3617⟩,⟨⟨(R u68 Z586 68),Z5372,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1750,(R Z6530 u64 64),Z1750,Z1750⟩,⟨(R u117 Z2747 117),(R (R Z7478 u16 16) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3873⟩,⟨⟨(R Z967 u91 91),(R Z5583 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1959,(R Z6825 u46 46),Z1959,Z1959⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7793 u46 46) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4808 u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1302,(R Z5852 u112 112),Z1302,Z1302⟩,⟨Z2185,(R Z7148 u46 46),Z2185,Z2185⟩,Z3413⟩,⟨⟨Z387,(R Z5103 u86 86),Z387,Z387⟩,⟨(R u32 Z1513 32),(R Z6298 u16 16),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2585,(R Z7397 u64 64),Z2585,Z2585⟩,Z3691⟩,⟨⟨Z669,(R (R Z5423 u91 91) u109 109),Z669,Z669⟩,⟨Z1803,Z6610,Z1803,Z1803⟩,⟨(R u117 Z2784 117),(R Z7553 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5689 u112 112) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,(R Z6870 u46 46),Z1984,Z1984⟩,(R u124 Z3093 124),Z4566⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4848 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1331,Z5990,Z1331,Z1331⟩,⟨(R (R Z2240 u111 111) u123 123),Z7232,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3493⟩,⟨⟨Z459,(R (R Z5144 u86 86) u120 120),Z459,Z459⟩,⟨(R u32 Z1557 32),Z6354,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2663 u123 123),(R Z7429 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3741⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z5487 u91 91) u109 109),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1837 4),(R Z6674 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2865,Z7662,Z2865,Z2865⟩,(R Z4150 u86 86)⟩,⟨⟨Z1087,(R (R Z5734 u112 112) u120 120),Z1087,Z1087⟩,⟨Z2030,(R Z6941 u16 16),Z2030,Z2030⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4635 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4752 u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1176 87),(R Z5791 u109 109),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2112 121),(R Z7072 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4874 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1469,(R Z6110 u16 16),Z1469,Z1469⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z7306 u16 16) u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3581⟩,⟨⟨(R Z543 u91 91),(R Z5322 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1694 65),Z6470,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2732 53),(R (R Z7457 u16 16) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3827⟩,⟨⟨Z905,(R Z5552 u112 112),Z905,Z905⟩,⟨(R u117 Z1909 117),(R Z6783 u16 16),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2943 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4792 u78 78) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5827 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2169,Z7118,Z2169,Z2169⟩,Z3355⟩,⟨⟨(R u4 Z353 4),(R (R Z4894 u78 78) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1501 32),Z6210,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7361 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R u68 Z592 68),Z5389,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1762,Z6546,Z1762,Z1762⟩,⟨(R u117 Z2752 117),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3877⟩,⟨⟨(R u4 Z978 4),(R Z5656 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R Z6838 u64 64),Z1965,Z1965⟩,⟨(R u121 Z2980 121),(R Z7813 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4815 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1313,(R Z5865 u120 120),Z1313,Z1313⟩,⟨Z2189,(R Z7162 u64 64),Z2189,Z2189⟩,Z3422⟩,⟨⟨(R u65 Z415 65),(R (R Z5111 u86 86) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1517,(R Z6312 u16 16),Z1517,Z1517⟩,⟨Z2608,(R Z7405 u16 16),Z2608,Z2608⟩,Z3712⟩,⟨⟨(R u79 Z732 79),(R Z5448 u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1814,(R Z6628 u64 64),Z1814,Z1814⟩,⟨Z2806,Z7576,Z2806,Z2806⟩,(R Z4008 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z5710 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,(R Z6879 u46 46),Z2007,Z2007⟩,(R u124 Z3097 124),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4852 u78 78) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,Z6010,Z1338,Z1338⟩,⟨Z2253,(R Z7256 u64 64),Z2253,Z2253⟩,Z3501⟩,⟨⟨Z466,(R Z5156 u86 86),Z466,Z466⟩,⟨(R u87 Z1594 87),Z6378,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2670,(R Z7434 u16 16),Z2670,Z2670⟩,Z3762⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5498 u91 91),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1853 68),(R Z6694 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2883 u64 64),Z7667,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4159 u86 86) u109 109)⟩,⟨⟨Z1097,(R Z5749 u120 120),Z1097,Z1097⟩,⟨Z2042,Z6976,Z2042,Z2042⟩,(R Z3180 u64 64),(R Z4650 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4676,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1157 87),(R Z5766 u109 109),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2053,(R Z7021 u64 64),Z2053,Z2053⟩,Z3197⟩,⟨⟨(R u65 Z219 65),(R Z4858 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1349,Z6034,Z1349,Z1349⟩,⟨(R Z2267 u60 60),(R Z7288 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3531⟩,⟨⟨Z490,(R (R Z5166 u86 86) u109 109),Z490,Z490⟩,⟨(R u32 Z1611 32),Z6410,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2706 124),(R Z7442 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R Z5524 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),Z6719,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2920 57),Z7676,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4758 u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1181 87),(R Z5800 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2131 u109 109),(R Z7080 u16 16),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u87 Z310 87),(R (R Z4881 u78 78) u109 109),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1476,Z6138,Z1476,Z1476⟩,⟨(R u47 Z2403 47),Z7334,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3593⟩,⟨⟨(R u4 Z561 4),Z5352,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1712,(R Z6492 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R Z7466 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3835⟩,⟨⟨(R Z916 u86 86),(R Z5565 u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1937,(R Z6791 u16 16),Z1937,Z1937⟩,⟨(R u57 Z2953 57),(R Z7753 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4798 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1271 121),(R Z5837 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z7131,Z2177,Z2177⟩,Z3375⟩,⟨⟨(R u68 Z371 68),(R Z5074 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1506,Z6262,Z1506,Z1506⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7379 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩,⟨⟨(R Z621 u15 15),(R Z5402 u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1788,(R Z6566 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2757 53),Z7510,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3882⟩,⟨⟨(R u4 Z987 4),(R Z5673 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1972,(R Z6847 u64 64),Z1972,Z1972⟩,⟨(R u57 Z3012 57),(R Z7832 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4510⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4822 u78 78) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1320,Z5958,Z1320,Z1320⟩,⟨Z2217,(R Z7172 u64 64),Z2217,Z2217⟩,Z3430⟩,⟨⟨(R u65 Z427 65),(R (R Z5130 u86 86) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z6330 u16 16),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2634,(R Z7418 u16 16),Z2634,Z2634⟩,Z3729⟩,⟨⟨(R u79 Z739 79),(R (R Z5466 u91 91) u112 112),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1825 4),(R Z6650 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),Z7641,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R Z5721 u120 120),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2022,(R Z6897 u46 46),Z2022,Z2022⟩,(R u124 (R Z3102 u123 123) 124),(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1162 87),(R Z5772 u112 112),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7038 u16 16),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3203⟩,⟨⟨Z250,(R Z4862 u78 78),Z250,Z250⟩,⟨Z1396,Z6054,Z1396,Z1396⟩,⟨(R u124 Z2278 124),(R Z7295 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3550⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5174 u86 86) u112 112) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6434 u46 46),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z7446 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R Z5538 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),Z6734,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2932 121),(R (R Z7684 u46 46) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1196 32),(R Z5813 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2157 u46 46),Z7087,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3331⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1484,Z6170,Z1484,Z1484⟩,⟨(R u47 Z2409 47),Z7343,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3613⟩,⟨⟨(R u68 Z580 68),(R Z5365 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1743,Z6506,Z1743,Z1743⟩,⟨(R u117 Z2743 117),(R Z7472 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3861⟩,⟨⟨Z941,Z5576,Z941,Z941⟩,⟨Z1951,Z6819,Z1951,Z1951⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7765 u46 46) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1288,(R Z5846 u112 112),Z1288,Z1288⟩,⟨Z2182,Z7139,Z2182,Z2182⟩,Z3386⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1510,(R Z6278 u46 46),Z1510,Z1510⟩,⟨Z2576,(R Z7391 u64 64),Z2576,Z2576⟩,Z3677⟩,⟨⟨Z657,Z5417,Z657,Z657⟩,⟨Z1797,Z6594,Z1797,Z1797⟩,⟨(R u53 Z2761 53),Z7525,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5683 u109 109) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,(R Z6859 u46 46),Z1976,Z1976⟩,⟨(R u124 Z3090 124),(R Z7844 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩,(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4842 u78 78) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1328,Z5974,Z1328,Z1328⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7197 u16 16),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3458⟩,⟨⟨Z436,(R Z5137 u86 86),Z436,Z436⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z6346 u16 16) u64 64),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2649,(R Z7424 u16 16),Z2649,Z2649⟩,Z3737⟩,⟨⟨(R u79 Z748 79),(R Z5480 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1833 4),Z6666,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2846 117),(R Z7659 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5728 u109 109) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2027 u111 111),(R Z6934 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4718 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1169 87),(R Z5785 u120 120),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2086 57),(R Z7068 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3207⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4868 u78 78) u109 109),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u124 Z1436 124),Z6074,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2320 u46 46),(R Z7302 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3568⟩,⟨⟨Z523,(R (R Z5188 u86 86) u120 120),Z523,Z523⟩,⟨(R u1 Z1663 1),Z6454,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),(R Z7451 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3806⟩,⟨⟨Z885,(R Z5547 u120 120),Z885,Z885⟩,⟨(R u117 Z1900 117),(R Z6775 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2940 121),(R Z7701 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4787 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1205 u23 23),(R (R Z5821 u109 109) u112 112),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2164,Z7112,Z2164,Z2164⟩,Z3351⟩,⟨⟨(R u4 Z341 4),(R (R Z4890 u78 78) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1498,Z6194,Z1498,Z1498⟩,⟨(R u47 Z2418 47),Z7356,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3619⟩,⟨⟨(R u68 Z587 68),Z5381,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1755,Z6534,Z1755,Z1755⟩,⟨(R u117 Z2748 117),(R (R Z7479 u16 16) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3874⟩,⟨⟨Z970,Z5586,Z970,Z970⟩,⟨Z1961,(R Z6828 u64 64),Z1961,Z1961⟩,⟨(R u121 Z2977 121),(R Z7799 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1305,(R Z5853 u120 120),Z1305,Z1305⟩,⟨Z2186,(R Z7154 u46 46),Z2186,Z2186⟩,Z3415⟩,⟨⟨(R u1 Z389 1),(R Z5104 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1514 32),(R Z6302 u16 16),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2598,(R Z7399 u16 16),Z2598,Z2598⟩,Z3696⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5424 u91 91) u112 112),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1805,(R Z6614 u46 46),Z1805,Z1805⟩,⟨(R u117 Z2785 117),(R (R Z7563 u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u68 Z1010 68),(R Z5692 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u47 Z1986 47),(R Z6873 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u124 Z3094 124),(R Z4574 u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4849 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1335,Z5998,Z1335,Z1335⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7234 u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3495⟩,⟨⟨Z461,(R Z5147 u86 86),Z461,Z461⟩,⟨(R u32 Z1560 32),Z6358,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2665 u123 123),(R (R Z7430 u16 16) u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3756⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5489 u91 91) u112 112),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1838 4),Z6682,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2878,(R Z7663 u46 46),Z2878,Z2878⟩,(R Z4154 u86 86)⟩,⟨⟨Z1088,(R Z5737 u112 112),Z1088,Z1088⟩,⟨Z2032,(R (R Z6942 u16 16) u46 46),Z2032,Z2032⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4636 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1177 87),(R (R Z5792 u109 109) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2117 121),(R Z7073 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨Z281,(R Z4875 u78 78),Z281,Z281⟩,⟨Z1470,Z6114,Z1470,Z1470⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z7310,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3585⟩,⟨⟨(R u4 Z548 4),(R Z5326 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),Z6474,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),(R (R Z7460 u16 16) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3828⟩,⟨⟨(R Z911 u86 86),Z5558,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1913 117),(R Z6784 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2944 121),(R Z7732 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4793 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z5828 u109 109) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z7119,Z2171,Z2171⟩,Z3357⟩,⟨⟨(R u68 Z361 68),(R Z4897 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1502 32),Z6214,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2507,Z7364,Z2507,Z2507⟩,Z3641⟩,⟨⟨Z599,(R (R Z5390 u109 109) u112 112),Z599,Z599⟩,⟨Z1763,Z6550,Z1763,Z1763⟩,⟨Z2753,(R (R Z7488 u16 16) u64 64),Z2753,Z2753⟩,Z3878⟩,⟨⟨(R u4 Z980 4),Z5657,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,Z6839,Z1966,Z1966⟩,⟨(R u121 Z2981 121),(R (R Z7814 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4817 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1315,Z5868,Z1315,Z1315⟩,⟨(R u47 Z2194 47),(R Z7163 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3424⟩,⟨⟨(R u65 Z418 65),(R Z5113 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1518,(R Z6314 u16 16),Z1518,Z1518⟩,⟨Z2610,(R (R Z7407 u16 16) u46 46),Z2610,Z2610⟩,Z3713⟩,⟨⟨(R u79 Z733 79),(R (R Z5457 u91 91) u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1815,Z6630,Z1815,Z1815⟩,⟨(R u53 Z2807 53),(R Z7577 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u68 Z1016 68),(R Z5717 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2009,(R (R Z6880 u46 46) u64 64),Z2009,Z2009⟩,(R u124 Z3098 124),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4853 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1339,(R Z6014 u46 46),Z1339,Z1339⟩,⟨(R Z2263 u60 60),(R Z7261 u46 46),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3503⟩,⟨⟨Z476,(R (R Z5157 u86 86) u109 109),Z476,Z476⟩,⟨(R u79 Z1595 79),(R Z6386 u46 46),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2691 u60 60),(R Z7435 u16 16),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3763⟩,⟨⟨Z811,(R Z5502 u91 91),Z811,Z811⟩,⟨(R u68 Z1854 68),(R (R Z6698 u46 46) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2884 u64 64),(R Z7669 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4166 u86 86)⟩,⟨⟨Z1098,(R Z5753 u109 109),Z1098,Z1098⟩,⟨Z2044,(R Z6978 u46 46),Z2044,Z2044⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4658 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4678 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1158 87),(R Z5767 u109 109),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2056,(R Z7026 u64 64),Z2056,Z2056⟩,Z3198⟩,⟨⟨Z225,(R Z4859 u78 78),Z225,Z225⟩,⟨Z1358,Z6038,Z1358,Z1358⟩,⟨(R Z2268 u60 60),(R (R Z7289 u46 46) u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3533⟩,⟨⟨(R Z491 u78 78),(R (R (R Z5168 u86 86) u109 109) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1617 32),Z6412,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2707 124),(R (R Z7443 u16 16) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3782⟩,⟨⟨(R u65 Z845 65),(R Z5525 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),(R Z6727 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2922 57),(R Z7677 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4759 u78 78) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1182,(R Z5801 u112 112),Z1182,Z1182⟩,⟨Z2136,(R (R Z7081 u16 16) u64 64),Z2136,Z2136⟩,(R u124 Z3291 124)⟩,⟨⟨(R u79 Z316 79),(R (R Z4882 u78 78) u109 109),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1478,(R Z6154 u46 46),Z1478,Z1478⟩,⟨(R u47 Z2404 47),Z7337,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3594⟩,⟨⟨(R u4 Z566 4),(R Z5356 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1729,Z6494,Z1729,Z1729⟩,⟨(R u117 Z2740 117),(R (R Z7467 u16 16) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3837⟩,⟨⟨Z917,(R Z5567 u112 112),Z917,Z917⟩,⟨(R Z1945 u46 46),(R (R Z6792 u16 16) u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2954 57),(R Z7755 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4799 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1279 121),(R (R Z5839 u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2178,Z7132,Z2178,Z2178⟩,Z3382⟩,⟨⟨(R u68 Z372 68),(R Z5087 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1507,Z6266,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7384 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨(R u79 Z637 79),Z5407,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1789,(R Z6568 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2758 53),(R Z7511 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3883⟩,⟨⟨(R u4 Z989 4),(R Z5676 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,Z6850,Z1973,Z1973⟩,⟨(R u57 Z3014 57),(R Z7833 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4520⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4824 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨Z2219,(R Z7184 u46 46),Z2219,Z2219⟩,Z3445⟩,⟨⟨(R u65 Z428 65),(R (R Z5131 u86 86) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6334 u16 16) u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2635,(R (R Z7419 u16 16) u46 46),Z2635,Z2635⟩,Z3732⟩,⟨⟨(R u79 Z742 79),(R Z5472 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1827 4),(R Z6652 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2843 117),(R Z7642 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5723,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2024 u111 111),(R Z6900 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 (R Z3103 u123 123) 124),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4694 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1163 87),(R Z5773 u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7049 u46 46),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3204⟩,⟨⟨Z251,(R Z4863 u78 78),Z251,Z251⟩,⟨(R u32 Z1400 32),Z6058,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2282 124),(R Z7296 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3563⟩,⟨⟨(R Z515 u15 15),(R (R Z5177 u86 86) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z6442,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u53 Z2724 53),(R Z7447 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩,⟨⟨Z859,Z5541,Z859,Z859⟩,⟨(R u53 Z1885 53),Z6738,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2933 121),(R Z7687 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4766 u78 78) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1197 32),Z5816,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2159 u46 46),(R Z7091 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3337⟩,⟨⟨Z334,(R (R Z4887 u78 78) u112 112),Z334,Z334⟩,⟨Z1495,(R Z6174 u16 16),Z1495,Z1495⟩,⟨(R u47 Z2412 47),(R Z7349 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3614⟩,⟨⟨(R u68 Z581 68),(R Z5366 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1744,(R Z6518 u46 46),Z1744,Z1744⟩,⟨(R u117 Z2744 117),(R (R Z7473 u16 16) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3866⟩,⟨⟨(R u87 Z944 87),Z5580,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1954,Z6820,Z1954,Z1954⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7768 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1299,(R (R Z5848 u112 112) u120 120),Z1299,Z1299⟩,⟨Z2183,(R Z7141 u46 46),Z2183,Z2183⟩,Z3390⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1511 32),Z6286,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2581,(R Z7393 u46 46),Z2581,Z2581⟩,Z3689⟩,⟨⟨Z658,(R Z5421 u91 91),Z658,Z658⟩,⟨Z1799,Z6602,Z1799,Z1799⟩,⟨(R u53 Z2762 53),(R Z7530 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨(R u68 Z1004 68),(R Z5686 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R Z6865 u46 46),Z1977,Z1977⟩,⟨(R u124 Z3091 124),(R (R Z7845 u46 46) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4550⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4843 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1329,Z5982,Z1329,Z1329⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z7198 u16 16) u46 46),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3489⟩,⟨⟨Z440,(R (R Z5140 u86 86) u109 109),Z440,Z440⟩,⟨Z1553,(R (R Z6348 u16 16) u64 64),Z1553,Z1553⟩,⟨(R Z2660 u123 123),(R Z7425 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3738⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1834 4),(R Z6670 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7660,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,(R Z4134 u86 86)⟩,⟨⟨Z1077,(R Z5731 u109 109),Z1077,Z1077⟩,⟨(R Z2028 u111 111),(R Z6936 u16 16),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4633 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4720 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1173 87),(R (R Z5789 u109 109) u112 112),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨(R u57 Z2089 57),(R Z7070 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3209⟩,⟨⟨(R Z276 u78 78),(R (R Z4869 u78 78) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6078,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2391,(R (R Z7303 u16 16) u46 46),Z2391,Z2391⟩,Z3569⟩,⟨⟨(R u79 Z526 79),(R (R Z5189 u86 86) u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1689 65),Z6462,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R (R Z7452 u16 16) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3823⟩,⟨⟨Z887,Z5550,Z887,Z887⟩,⟨(R u117 Z1903 117),(R Z6781 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2941 121),(R Z7714 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4788 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5822 u109 109) u112 112),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2166,(R Z7114 u46 46),Z2166,Z2166⟩,Z3352⟩,⟨⟨(R u4 Z346 4),(R Z4892 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1499,Z6202,Z1499,Z1499⟩,⟨(R u47 (R Z2426 u15 15) 47),Z7357,(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,Z3620⟩,⟨⟨(R u68 Z589 68),(R Z5382 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1760,Z6538,Z1760,Z1760⟩,⟨(R u117 Z2749 117),(R (R Z7482 u16 16) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3875⟩,⟨⟨(R u4 Z973 4),Z5654,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z6829,Z1962,Z1962⟩,⟨(R u121 Z2978 121),(R Z7804 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4811 u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1310,Z5856,Z1310,Z1310⟩,⟨Z2187,(R Z7157 u64 64),Z2187,Z2187⟩,Z3417⟩,⟨⟨(R u1 Z392 1),(R (R Z5107 u86 86) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1515 32),(R Z6306 u16 16),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2602,(R Z7400 u16 16),Z2602,Z2602⟩,Z3707⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z5430 u91 91),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1808,Z6622,Z1808,Z1808⟩,⟨(R u117 Z2787 117),(R Z7566 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u68 Z1012 68),Z5697,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u47 Z1995 47),(R Z6874 u46 46),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u124 Z3095 124),Z4582⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4850 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1336,Z6002,Z1336,Z1336⟩,⟨Z2242,(R Z7237 u64 64),Z2242,Z2242⟩,Z3496⟩,⟨⟨Z462,(R (R Z5149 u86 86) u109 109),Z462,Z462⟩,⟨Z1566,Z6362,Z1566,Z1566⟩,⟨Z2666,(R Z7432 u16 16),Z2666,Z2666⟩,Z3757⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R (R Z5490 u91 91) u112 112) u120 120),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u68 Z1848 68),(R Z6686 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2880 u64 64),Z7665,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4157 u86 86) u109 109)⟩,⟨⟨Z1090,Z5746,Z1090,Z1090⟩,⟨Z2033,(R (R Z6945 u16 16) u64 64),Z2033,Z2033⟩,Z3158,(R Z4646 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4754 u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1178 87),(R Z5795 u109 109),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2119 121),(R Z7076 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3259 u123 123)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1471,Z6122,Z1471,Z1471⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7316 u46 46),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3586⟩,⟨⟨(R u4 Z554 4),Z5329,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1700 65),(R Z6478 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z7461 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3829⟩,⟨⟨(R Z913 u86 86),(R (R Z5559 u109 109) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1919 u109 109),(R Z6787 u16 16),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7737 u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4794 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5831 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,(R Z7124 u46 46),Z2173,Z2173⟩,Z3359⟩,⟨⟨(R u68 Z365 68),(R (R Z4899 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1503 32),(R Z6218 u46 46),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7366 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3644⟩,⟨⟨Z605,(R (R Z5393 u109 109) u120 120),Z605,Z605⟩,⟨Z1764,Z6552,Z1764,Z1764⟩,⟨(R u53 Z2754 53),Z7501,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3879⟩,⟨⟨(R u4 Z982 4),Z5658,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,Z6842,Z1968,Z1968⟩,⟨(R u121 Z2982 121),(R Z7817 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4414⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4818 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1316,(R Z5871 u120 120),Z1316,Z1316⟩,⟨(R u47 Z2196 47),(R Z7166 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3425⟩,⟨⟨(R u65 Z421 65),(R Z5114 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1519,(R Z6318 u16 16),Z1519,Z1519⟩,⟨Z2611,(R (R Z7410 u16 16) u64 64),Z2611,Z2611⟩,Z3725⟩,⟨⟨(R u79 Z734 79),(R (R Z5460 u91 91) u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1817,Z6634,Z1817,Z1817⟩,⟨(R u53 Z2808 53),Z7586,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4023 u78 78) u112 112)⟩,⟨⟨Z1023,(R Z5718 u112 112),Z1023,Z1023⟩,⟨Z2010,(R Z6883 u64 64),Z2010,Z2010⟩,(R u124 (R Z3099 u123 123) 124),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4854 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1340,Z6022,Z1340,Z1340⟩,⟨Z2264,(R Z7274 u46 46),Z2264,Z2264⟩,Z3505⟩,⟨⟨Z482,(R (R Z5158 u86 86) u112 112),Z482,Z482⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6394,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u124 Z2694 124),(R Z7438 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3775⟩,⟨⟨(R u1 Z814 1),(R (R Z5505 u91 91) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R (R Z6700 u46 46) u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2885 u64 64),Z7671,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4170 u86 86)⟩,⟨⟨Z1100,(R Z5754 u112 112),Z1100,Z1100⟩,⟨Z2047,(R Z6981 u64 64),Z2047,Z2047⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4660 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4686,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1160 87),(R Z5769 u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2060,(R (R Z7033 u46 46) u64 64),Z2060,Z2060⟩,Z3199⟩,⟨⟨Z228,(R (R Z4860 u78 78) u109 109),Z228,Z228⟩,⟨Z1394,(R Z6042 u16 16),Z1394,Z1394⟩,⟨(R u124 Z2271 124),(R Z7292 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3545⟩,⟨⟨(R Z492 u78 78),(R (R Z5171 u86 86) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6418,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2715 u120 120),(R Z7444 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3783⟩,⟨⟨(R u65 Z849 65),(R Z5528 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),(R Z6730 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2927 57),(R Z7678 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1193 32),Z5802,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2145,Z7084,Z2145,Z2145⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4883 u78 78) u112 112),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1479,Z6162,Z1479,Z1479⟩,⟨(R u47 Z2406 47),(R Z7339 u46 46),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3595⟩,⟨⟨(R u68 Z574 68),(R Z5359 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1734,Z6496,Z1734,Z1734⟩,⟨(R u117 Z2741 117),(R Z7468 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3841⟩,⟨⟨(R Z938 u23 23),(R (R Z5568 u112 112) u120 120),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1948 u46 46),Z6796,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7758 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4802 u78 78) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1280 121),(R Z5842 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z7133 u46 46),Z2180,Z2180⟩,Z3384⟩,⟨⟨(R u68 Z373 68),(R (R Z5090 u86 86) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1508,Z6270,Z1508,Z1508⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩,⟨⟨(R u79 Z639 79),Z5411,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1790,Z6570,Z1790,Z1790⟩,⟨(R u53 Z2759 53),Z7514,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3884⟩,⟨⟨(R u4 Z990 4),Z5679,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1974,(R Z6852 u46 46),Z1974,Z1974⟩,⟨(R u57 Z3015 57),(R (R Z7839 u46 46) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4825 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1325,Z5966,Z1325,Z1325⟩,⟨Z2224,(R Z7191 u16 16),Z2224,Z2224⟩,Z3446⟩,⟨⟨(R u65 Z430 65),(R (R Z5134 u86 86) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z6336 u16 16) u46 46),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2639,(R (R Z7422 u16 16) u64 64),Z2639,Z2639⟩,Z3733⟩,⟨⟨(R u79 Z743 79),(R (R Z5473 u91 91) u109 109),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1828 4),Z6654,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2844 117),(R Z7648 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4048 u78 78)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5724,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2025 u111 111),Z6920,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4622 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1164 87),Z5778,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7053 u16 16),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3205⟩,⟨⟨Z254,(R (R Z4864 u78 78) u120 120),Z254,Z254⟩,⟨(R Z1418 u60 60),Z6066,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2284 124),(R Z7297 u16 16),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3564⟩,⟨⟨Z517,(R Z5182 u86 86),Z517,Z517⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z6446 u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u53 Z2725 53),(R Z7448 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3799⟩,⟨⟨Z864,(R Z5543 u109 109),Z864,Z864⟩,⟨(R u53 Z1888 53),(R Z6760 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2934 121),(R Z7693 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4767 u78 78) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1200 32),(R (R Z5817 u109 109) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2161 u46 46),Z7108,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3339⟩,⟨⟨(R u4 Z335 4),(R (R Z4888 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1496,Z6182,Z1496,Z1496⟩,⟨(R u47 Z2413 47),(R Z7352 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3615⟩,⟨⟨(R u68 Z583 68),(R Z5369 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1749,Z6526,Z1749,Z1749⟩,⟨(R u117 Z2745 117),(R (R Z7475 u16 16) u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3868⟩,⟨⟨(R u87 Z956 87),(R Z5582 u120 120),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1955,Z6823,Z1955,Z1955⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7783 u46 46),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,Z4382⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4807 u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1300,(R (R Z5849 u112 112) u120 120),Z1300,Z1300⟩,⟨Z2184,(R Z7144 u64 64),Z2184,Z2184⟩,Z3412⟩,⟨⟨Z384,(R (R Z5101 u86 86) u91 91),Z384,Z384⟩,⟨(R u32 Z1512 32),(R Z6294 u16 16),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2582,(R (R Z7394 u46 46) u64 64),Z2582,Z2582⟩,Z3690⟩,⟨⟨Z660,(R Z5422 u91 91),Z660,Z660⟩,⟨Z1802,Z6606,Z1802,Z1802⟩,⟨(R u53 Z2763 53),(R Z7535 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5687 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u47 Z1982 47),(R Z6868 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u124 Z3092 124),(R (R Z7851 u46 46) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩,(R Z4564 u112 112)⟩⟩,⟨⟨⟨Z175,(R (R Z4845 u78 78) u120 120),Z175,Z175⟩,⟨Z1330,Z5986,Z1330,Z1330⟩,⟨(R Z2239 u123 123),(R (R Z7201 u16 16) u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3491⟩,⟨⟨Z453,(R (R Z5141 u86 86) u112 112),Z453,Z453⟩,⟨(R u32 Z1554 32),Z6350,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2661 u123 123),(R Z7428 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3739⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1836 4),(R Z6672 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7661,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,(R Z4149 u86 86)⟩,⟨⟨Z1081,(R Z5732 u112 112),Z1081,Z1081⟩,⟨(R Z2029 u111 111),(R Z6940 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4634 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1175 87),(R Z5790 u109 109),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u57 Z2095 57),(R Z7071 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4872 u78 78) u120 120),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1447,(R Z6098 u64 64),Z1447,Z1447⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z7305 u16 16),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3570⟩,⟨⟨(R u79 Z532 79),(R Z5192 u86 86),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1692 65),Z6466,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R Z7455 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3826⟩,⟨⟨Z899,(R Z5551 u109 109),Z899,Z899⟩,⟨(R u117 Z1907 117),(R Z6782 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2942 121),(R Z7728 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4312⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4789 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,(R (R Z5824 u109 109) u120 120),Z1235,Z1235⟩,⟨Z2167,(R Z7117 u64 64),Z2167,Z2167⟩,Z3353⟩,⟨⟨(R u4 Z347 4),(R Z4893 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1500,Z6206,Z1500,Z1500⟩,⟨(R u47 Z2459 47),(R Z7358 u46 46),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3633⟩,⟨⟨(R u68 Z590 68),(R Z5383 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,Z6540,Z1761,Z1761⟩,⟨(R u117 Z2751 117),(R (R Z7484 u16 16) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3876⟩,⟨⟨(R u4 Z976 4),(R Z5655 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R Z6835 u46 46),Z1963,Z1963⟩,⟨(R u121 Z2979 121),(R Z7807 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4812 u78 78) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1311,(R Z5859 u120 120),Z1311,Z1311⟩,⟨Z2188,(R Z7159 u46 46),Z2188,Z2188⟩,Z3418⟩,⟨⟨(R u1 Z398 1),(R (R Z5108 u86 86) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1516 32),(R Z6310 u16 16),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2607,(R Z7401 u16 16),Z2607,Z2607⟩,Z3710⟩,⟨⟨(R Z677 u46 46),(R (R Z5447 u91 91) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1813,(R Z6626 u64 64),Z1813,Z1813⟩,⟨(R (R Z2805 u86 86) u120 120),Z7567,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z5704 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2004,(R Z6877 u64 64),Z2004,Z2004⟩,(R u124 Z3096 124),Z4586⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4851 u78 78) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1337,Z6006,Z1337,Z1337⟩,⟨Z2243,(R Z7244 u46 46),Z2243,Z2243⟩,Z3498⟩,⟨⟨Z464,(R (R Z5150 u86 86) u112 112),Z464,Z464⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6370,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2667,(R (R Z7433 u16 16) u64 64),Z2667,Z2667⟩,Z3760⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5493 u91 91) u112 112),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u68 Z1851 68),(R Z6688 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2881 u64 64),(R Z7666 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4158 u86 86) u109 109)⟩,⟨⟨Z1093,(R Z5748 u120 120),Z1093,Z1093⟩,⟨Z2038,Z6964,Z2038,Z2038⟩,(R (R Z3179 u46 46) u64 64),(R Z4647 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4756 u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1179 87),(R Z5796 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u121 Z2123 121),(R Z7077 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R Z304 u23 23),(R (R Z4877 u78 78) u109 109),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1472,Z6126,Z1472,Z1472⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z7328 u46 46),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3589⟩,⟨⟨(R u4 Z555 4),(R Z5332 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1703 65),Z6486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),(R Z7463 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩,⟨⟨Z914,(R Z5561 u109 109),Z914,Z914⟩,⟨Z1924,(R Z6788 u16 16),Z1924,Z1924⟩,⟨(R u57 Z2951 57),(R Z7740 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4795 u78 78) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1268 121),(R (R Z5833 u109 109) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2175,(R Z7127 u64 64),Z2175,Z2175⟩,Z3372⟩,⟨⟨(R u68 Z366 68),(R (R Z4900 u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1504 32),(R Z6234 u16 16),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3645⟩,⟨⟨Z606,(R Z5396 u109 109),Z606,Z606⟩,⟨Z1765,(R Z6554 u46 46),Z1765,Z1765⟩,⟨(R u53 Z2755 53),Z7502,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3880⟩,⟨⟨(R u4 Z984 4),Z5662,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1970,Z6843,Z1970,Z1970⟩,⟨(R u57 Z3010 57),(R Z7822 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4418⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4819 u78 78) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1317,Z5947,Z1317,Z1317⟩,⟨Z2198,(R Z7168 u46 46),Z2198,Z2198⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R Z5127 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1520,(R Z6322 u16 16),Z1520,Z1520⟩,⟨Z2613,(R Z7413 u16 16),Z2613,Z2613⟩,Z3726⟩,⟨⟨(R u79 Z736 79),(R Z5463 u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1818,(R Z6638 u46 46),Z1818,Z1818⟩,⟨(R u53 Z2809 53),(R Z7596 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u53 Z1032 53),Z5719,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2013,Z6889,Z2013,Z2013⟩,(R u124 (R Z3100 u123 123) 124),Z4598⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4855 u78 78) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1346,(R Z6026 u64 64),Z1346,Z1346⟩,⟨(R Z2265 u60 60),(R Z7279 u46 46),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3506⟩,⟨⟨(R Z487 u78 78),(R Z5164 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1607 32),(R Z6398 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u124 Z2700 124),(R Z7439 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z5508 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),(R Z6710 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2914 57),(R Z7672 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4174 u86 86) u120 120)⟩,⟨⟨Z1101,(R (R Z5761 u109 109) u112 112),Z1101,Z1101⟩,⟨Z2050,(R Z6988 u46 46),Z2050,Z2050⟩,(R Z3183 u46 46),(R Z4670 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26012 ok26012)
