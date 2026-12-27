import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s34589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 855785089639366712) (lf 90117)) (node (lf 3288670247) (lf 1135019265209892940) (lf 3288670247) (lf 3288670247)) (node (lf 4094107697) (lf 9372080992216517935150) (lf 4094107697) (lf 4094107697)) (node (lf 15101272225) (lf 6936651389728249266190) (lf 15101272225) (lf 15101272225))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 8486511193479468286030) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6789122476433113088020) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 12080021511) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1022418280415428628) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 104463671476246) (lf 679987) (lf 679987))) (node (node (lf 18144022454287) (lf 954857684640038917) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399583387) (lf 1144016568389681182) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210438467608) (lf 15235268670) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3547567) (lf 882793493264105504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3375425) (lf 8117540273311982485564) (lf 1204363)) (node (lf 12416589993) (lf 1144030862511161428) (lf 12416589993) (lf 12416589993)) (node (lf 8338874188302428700867) (lf 1144016568389681206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 84671925010446) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 117659421818926) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 9298167937122211463254) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 104463537258516) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136316053) (lf 14228168788) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 123159664394326) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 1022405086678351898) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800679) (lf 720660608143589402) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830175) (lf 927837189676056622) (lf 6509830175) (lf 6509830175)) (node (lf 4094074925) (lf 1008923970718318622) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1044959922884509788) (lf 1810635) (lf 1810635)) (node (lf 3260687) (lf 6936768495413189017636) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3457357) (lf 127556100358206) (lf 1105927)) (node (lf 12550758539) (lf 131948912345093) (lf 12550758539) (lf 12550758539)) (node (lf 1630279) (lf 8855355991966666555450) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 792711605111881742) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81604190059559036492267526) (lf 3473779) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 1022407284762116108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194287) (lf 6493974572352735019030) (lf 16175194287) (lf 16175194287))) (node (node (lf 117657945956486) (lf 16107044869) (lf 117657945956486) (lf 117657945956486)) (node (lf 31339772698647) (lf 138553901154406) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1022425977802244128) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510681304) (lf 10335420442) (lf 16510681304) (lf 16510681304))) (node (node (lf 12013854883) (lf 98964972798004) (lf 12013854883) (lf 12013854883)) (node (lf 4228341815) (lf 8264979109117012951084) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 7010483400919983849484) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 8560081975002093977638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1187975) (lf 3490133) (lf 127556637229126) (lf 1187975)) (node (lf 103915728511147) (lf 442398) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416071) (lf 9298086866831360507980) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 8117459183229922230286) (lf 909411) (lf 909411))) (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523155985) (lf 1022405085873045518) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856689) (lf 792716003158392854) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393367) (lf 123154228576286) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 1080962874132037662) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 1022425978875985968) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980476092) (lf 792721500716531744) (lf 16980476092) (lf 16980476092))) (node (node (lf 1368103) (lf 131950321729590) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 95664222945326) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089175) (lf 8117459182130410602508) (lf 2089175) (lf 2089175)) (node (lf 3375405) (lf 8560118009296671146032) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3473719) (lf 107764488110136) (lf 548875)) (node (lf 3825541157) (lf 1008919575289135182) (lf 3825541157) (lf 3825541157)) (node (lf 1441185969646010416) (lf 8265069185507607035956) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 843875) (lf 675618014800035854) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3490145) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 123156845821996) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980291) (lf 8855473096552094679118) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 6789140490831622602772) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 442375) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 13825245262) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 1022438071625023508) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 108861718052886) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121423) (lf 94566926286892) (lf 34636831121423) (lf 34636831121423)) (node (lf 855787295844221098) (lf 1080976068271767582) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101272279) (lf 1022435875957178438) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 972865486348484640) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7305793463174249873470) (lf 1597587)) (node (lf 3154485291) (lf 1035945570965700694) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 1008919572671742006) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 7010483402019495477262) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797121270329483268) (lf 3391851) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 131953073193006) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 1080987063388242016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 120956211920916) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087049461892) (lf 14362386518) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 1022418280818081818) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 6789149501329412243482) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805772432) (lf 95666437914670) (lf 10805772432) (lf 10805772432)) (node (lf 11658900734477227950124) (lf 1035951066443415582) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1728667) (lf 5903597691702104670220) (lf 1728667) (lf 1728667)) (node (lf 3227925) (lf 96768029491236) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3440975) (lf 1044942872669454404) (lf 581639)) (node (lf 33538124898317) (lf 139647037456484) (lf 33538124898317) (lf 33538124898317)) (node (lf 98530627489893313900199942) (lf 8265069188806141919290) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145191) (lf 8560117990604973473806) (lf 16175145191) (lf 16175145191))) (node (node (lf 783705509597364358) (lf 3449251) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288719401) (lf 13690830902) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 1022420478901846028) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 7231844335302459260950) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797335) (lf 16912523388) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1044959918857977888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 15571026104) (lf 6789140497428692369440) (lf 15571026104) (lf 15571026104))) (node (node (lf 55528894308389) (lf 1080962875541815348) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228309039) (lf 8265069181109560524844) (lf 4228309039) (lf 4228309039)) (node (lf 123709890928845) (lf 738667310071709708) (lf 123709890928845) (lf 123709890928845)) (node (lf 3211553) (lf 8117396146029278461990) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1187973) (lf 3490135) (lf 14764703824) (lf 1187973)) (node (lf 97318390243469) (lf 14227767326) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286981) (lf 1008918473428697164) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 9530114062) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3539327) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328720) (lf 126456320278586) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192777) (lf 1022420479036063758) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990128) (lf 7969822184643240591382) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14563877013) (lf 138547525812254) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 116553870131230) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804116066455) (lf 11812167728) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884832141422) (lf 828750297735561248) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88858040197222780681601030) (lf 954865384510095418) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819316910) (lf 7600977388355065577518) (lf 12819316910) (lf 12819316910)) (node (lf 1843297) (lf 120955675049996) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 8117423173124600873008) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 104466221613116) (lf 1138821)) (node (lf 7046897705) (lf 1135020364721520718) (lf 7046897705) (lf 7046897705)) (node (lf 1597507) (lf 9371900851529957670964) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 5903651735997144842254) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3424613) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 138550008840236) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695947) (lf 9298122900026426048596) (lf 1695947) (lf 1695947)) (node (lf 8389501005) (lf 792714903646765076) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 13690830853) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 139651802185806) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 1022407285433204758) (lf 51133264076821) (lf 51133264076821)) (node (lf 135255098540210) (lf 118757322850326) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 34636696838159) (lf 1135001673023848492) (lf 34636696838159) (lf 34636696838159)) (node (lf 855786745484361882) (lf 1080977167783411742) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 124809065988176) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 120957017227296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3260741) (lf 8117459209618201296958) (lf 106501)) (node (lf 11745468587) (lf 123154228609120) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943860034904068) (lf 1035945568885194806) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 8117288046444081840142) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774698310208405636) (lf 3375473) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 102266661453876) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 1080990361923141732) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 6936669408524805292054) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650327059) (lf 15033491552) (lf 30238650327059) (lf 30238650327059)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679573217476) (lf 1044959918455324698) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023639) (lf 8117360110635189665818) (lf 2023639) (lf 2023639))) (node (node (lf 123156108083344) (lf 1135002772535476270) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100905971885) (lf 138546787418142) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555767885) (lf 7231790286609372577804) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162391) (lf 103365099356196) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3211601) (lf 127556503011396) (lf 1630343)) (node (lf 33538124849165) (lf 1135039055815114757) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023109831) (lf 9371900854828492554298) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145161) (lf 103363622961166) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 15033172022) (lf 7583703081) (lf 7583703081)) (node (lf 12322920480632667160590) (lf 124803965648908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974385) (lf 8117288050842128351254) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 17046741118) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1008900880973791262) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 124805576261668) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 90170691190816) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 112159112134710) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 8265105209906579554348) (lf 8523341871) (lf 8523341871)) (node (lf 1135030266232471756) (lf 792710505600253964) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178789) (lf 7231979452087373643814) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253521) (lf 3227993) (lf 127558113624156) (lf 1253521)) (node (lf 130304007577741) (lf 15435874334) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047159881) (lf 1035940071327170636) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 127552879132686) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 245767) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 113263388508236) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 1022435872199081998) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 7010609507207108591638) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 783720902222528556) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 139646432886814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106603593) (lf 15235219512) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902529086) (lf 7969840204539308245024) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338427555) (lf 1080966174076698682) (lf 127005338427555) (lf 127005338427555)) (node (lf 17047216302) (lf 8265069182209072152622) (lf 17047216302) (lf 17047216302)) (node (lf 53332287299617) (lf 5903624714399380570126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506479) (lf 108863462883376) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 108864268189756) (lf 1138823)) (node (lf 15637749927) (lf 1035944471454072916) (lf 15637749927) (lf 15637749927)) (node (lf 13624713411) (lf 954865381221548086) (lf 13624713411) (lf 13624713411)) (node (lf 107598382910851810972958756) (lf 7231817309306648477710) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13624270987) (lf 3359079) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 102266258800686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 9371981933915436531796) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7969840197942238478356) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980840614172431630340) (lf 13825515598) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 126458065109076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 124804636737558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 6936696432321592819738) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551816850382935736334) (lf 810743599364210734) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107771) (lf 116554944118814) (lf 8389107771) (lf 8389107771)) (node (lf 15101272265) (lf 1859664) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 747687703466000420) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3227975) (lf 12751339582) (lf 1155205)) (node (lf 11745452195) (lf 1080987064931844192) (lf 11745452195) (lf 11745452195)) (node (lf 918844288368394372) (lf 1144052852273938486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 747675608838094862) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 117659824472116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 1022398488668962828) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 693636811356061718) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517438318590189256710) (lf 1106020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846776247694688404) (lf 16107044964) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990910679573102740) (lf 1022413883174158368) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577798361) (lf 855768596964950042) (lf 16577798361) (lf 16577798361))) (node (node (lf 11208532131) (lf 918833288956182580) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198956) (lf 1144052852273938462) (lf 138551150198956) (lf 138551150198956)) (node (lf 1567305453124878412) (lf 7305586270103599759372) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 3522841) (lf 11006509092) (lf 3522841) (lf 3522841)))) (node (node (node (lf 598041) (lf 3375445) (lf 13288210502) (lf 598041)) (node (lf 90673421238059478307651596) (lf 1144052852743716988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466157489772093574) (lf 9298167921729048674362) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893027) (lf 104463134605326) (lf 893027) (lf 893027))) (node (node (lf 5435957263) (lf 3506557) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526737) (lf 16912449590) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714383) (lf 15234859020) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 8117315072439892623382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 8925921310) (lf 5973155865) (lf 5973155865)) (node (lf 3825655833) (lf 95661135872030) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1022425978204897318) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 91270202834976) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 774711505958748292) (lf 123154228576310) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216705591) (lf 9372080991117006307372) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101255887) (lf 103363488743436) (lf 15101255887) (lf 15101255887)) (node (lf 3309861) (lf 104464745218086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3244381) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 95669054717996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 9372081008709192351820) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 82473304375316) (lf 1859787) (lf 1859787))) (node (node (lf 1812111379) (lf 11678031918) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 13691027532) (lf 3691405331) (lf 3691405331)) (node (lf 1745107) (lf 1022401787740766228) (lf 1745107) (lf 1745107)) (node (lf 974931) (lf 7231979443291280621590) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 837764097616855084) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 963872580610506782) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287332425) (lf 12617277500) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 855771895499833376) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583082487942) (lf 1008918475777507404) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4228358177) (lf 9298122879135705120814) (lf 4228358177) (lf 4228358177)) (node (lf 1585320401323032608) (lf 5903633721598635327502) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375413) (lf 127555160834096) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 7969849224932702535736) (lf 90119)) (node (lf 3825541159) (lf 1144026464464650316) (lf 3825541159) (lf 3825541159)) (node (lf 4094107681) (lf 954862082686631988) (lf 4094107681) (lf 4094107681)) (node (lf 123709890961569) (lf 7010438366023221690382) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1812045835) (lf 3408225) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 113261241024556) (lf 1433647) (lf 1433647)) (node (lf 5167996995) (lf 9298167932724164952142) (lf 5167996995) (lf 5167996995)) (node (lf 7584194661) (lf 6936696429023057936404) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161191059) (lf 12080701492) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 116562057658446) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1022420479438716948) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 882787995705966614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636831121435) (lf 954857687928700972) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911276715) (lf 927853678659469342) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210304249880) (lf 1022425980218163268) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3383707) (lf 107762877497376) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3408193) (lf 118759872987196) (lf 1335435)) (node (lf 15637815465) (lf 1144030862645379156) (lf 15637815465) (lf 15637815465)) (node (lf 1613893) (lf 927853678659469366) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 6493974567954688507918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887652990688889487364) (lf 3260777) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 123156980039726) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 1080981565830103126) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135039063399170220) (lf 107762072190996) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 810731505810817156) (lf 14227767303) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 14362116182) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237843) (lf 1022407285701640218) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800663) (lf 7969714100451206758426) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830169) (lf 954858787440328750) (lf 6509830169) (lf 6509830169)) (node (lf 8389107765) (lf 1080981565829988382) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 15235514460) (lf 1810587) (lf 1810587)) (node (lf 3326223) (lf 7010555471708161441828) (lf 3326223) (lf 3326223)))) (node (node (node (lf 122887) (lf 3490125) (lf 891820483728162884) (lf 122887)) (node (lf 1417261) (lf 131950321729636) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 9298077849736501100602) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 8117360104038119899150) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370651179753903570950) (lf 3506547) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189365801) (lf 138550545711156) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062970472097464460) (lf 1022408384273760268) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718439) (lf 6789122477532624715798) (lf 17114718439) (lf 17114718439))) (node (node (lf 117657878806662) (lf 16107217008) (lf 117657878806662) (lf 117657878806662)) (node (lf 30239992635415) (lf 139653412798566) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 124805307826208) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510681272) (lf 120956614574106) (lf 16510681272) (lf 16510681272))) (node (node (lf 8338730055520019054755) (lf 1035926879268028468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341807) (lf 8265060173910305767468) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 720652911562194956) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 96768163708966) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253511) (lf 3408215) (lf 990910671452045392) (lf 1253511)) (node (lf 97318390292621) (lf 12482723870) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286983) (lf 8855392030659290234956) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 108861181181966) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 117660227125306) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412361) (lf 1022407284896333838) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124990184) (lf 8117360108436166410262) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14563877015) (lf 8926298142) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 1144013269854748702) (lf 12416622745) (lf 12416622745)) (node (lf 16577650887) (lf 124806381568048) (lf 16577650887) (lf 16577650887)) (node (lf 16980345020) (lf 96767761055776) (lf 16980345020) (lf 16980345020))) (node (node (lf 56628003282983) (lf 138547391594550) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216672799) (lf 1135002771930923054) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089167) (lf 108861046964236) (lf 2089167) (lf 2089167)) (node (lf 3440941) (lf 101166881374256) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 12348686392) (lf 548883)) (node (lf 7046766629) (lf 113256409186309) (lf 7046766629) (lf 7046766629)) (node (lf 1441185969646010400) (lf 8486430114392524308532) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 811075) (lf 7969669057857863204878) (lf 811075) (lf 811075))) (node (node (lf 2885902347) (lf 3514795) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994319) (lf 11543543852) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679563) (lf 9298194954321929224270) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 7231862348601457147924) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 1105974) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 126457662455886) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 15234924564) (lf 51132995624981) (lf 51132995624981)) (node (lf 1859795) (lf 972859988790345750) (lf 1859795) (lf 1859795))) (node (node (lf 17044242358287) (lf 1035922481221517356) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844221082) (lf 1135019264605519902) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384969) (lf 1022438074980466758) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 990879885126402080) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3457347) (lf 7969876249829001691198) (lf 1597603)) (node (lf 3959791659) (lf 1080981565829988357) (lf 3959791659) (lf 3959791659)) (node (lf 97926090784102505085681668) (lf 1135020364117164086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 7231844330904412749838) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112709673787531) (lf 3457387) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221903) (lf 138550143057966) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 1135030259721994336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 127553281785876) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087250813060) (lf 14362001415) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447589) (lf 139652339056726) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 1022425977399590938) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 8117315074638915878938) (lf 7986667575) (lf 7986667575))) (node (node (lf 123156108083344) (lf 1035923580733145134) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 1080987063388209182) (lf 103916399665325) (lf 103916399665325)) (node (lf 1663131) (lf 639588118269378572) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 7231952429390097743908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3457359) (lf 13153992772) (lf 1171591)) (node (lf 33538393350181) (lf 1135033558861054054) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 8855364999165921312826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 101164599672846) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927820697673220230) (lf 3187075) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719377) (lf 13825065014) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 1022421578413490188) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 7305631311597431685142) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410071) (lf 16912449543) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 837764092583575582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713690646) (lf 15235022880) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1024123) (lf 6936714450018637217824) (lf 1024123) (lf 1024123))) (node (node (lf 55528894341157) (lf 1135006071070359604) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309023) (lf 9371873825534146887724) (lf 4228309023) (lf 4228309023)) (node (lf 139103322218709) (lf 7969732107153134878732) (lf 139103322218709) (lf 139103322218709)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253509) (lf 3539287) (lf 15570108496) (lf 1253509)) (node (lf 130304007577765) (lf 14362001438) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 8855446073854818779212) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 8117540248023215046670) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 98964972404743) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026295952) (lf 131953878499386) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553310987325458780586000) (lf 1022425976594284558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124957360) (lf 8117396137233185439766) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12416458905) (lf 139646903238686) (lf 12416458905) (lf 12416458905)) (node (lf 33539064422427) (lf 117653515976734) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076770979996205891734) (lf 1022425979412856888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529086) (lf 101165807632416) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 102263507681338) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796044462) (lf 8265060175009817395246) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555800657) (lf 127552744914956) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359023) (lf 104465416306736) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7969876248729490063420) (lf 1204357)) (node (lf 11342766245) (lf 1008922873824018516) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 9298167918430513791028) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 6493947546356924235790) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624254603) (lf 3457381) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 139649520484396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197963) (lf 8855446078252865290324) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 96766955749396) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801155093) (lf 13691297868) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 117661971955796) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1022420479572934678) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 120956346138646) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551816850933027127318) (lf 1144008871808172037) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1548349) (lf 1135020364117164062) (lf 1548349) (lf 1548349)) (node (lf 123709622493337) (lf 124809334456400) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195149) (lf 127554087092256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3293509) (lf 108864402407486) (lf 172037)) (node (lf 11611234467) (lf 123154362826848) (lf 11611234467) (lf 11611234467)) (node (lf 117111747289283) (lf 1135024762163740726) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 87970459942926) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3408241) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458745999) (lf 112162266251316) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849485) (lf 9372026979807314968678) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 7010456384819777716246) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836371475) (lf 819205) (lf 47830836371475) (lf 47830836371475)) (node (lf 846777897163571364) (lf 138553498501216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 990910679573217428) (lf 15234973722) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17114783975) (lf 96767358402586) (lf 17114783975) (lf 17114783975))) (node (node (lf 123156108083344) (lf 1144009971790233646) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916332548268) (lf 139646433263646) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725987057749) (lf 666609716033650700) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211543) (lf 104464611000356) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335879) (lf 3244369) (lf 972886377069412422) (lf 335879)) (node (lf 59926403915789) (lf 1135039056419192944) (lf 59926403915789) (lf 59926403915789)) (node (lf 7896134315035445444742) (lf 8265105217603160948794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145129) (lf 855761999895183374) (lf 16175145129) (lf 16175145129))) (node (node (lf 1140973581) (lf 3416479) (lf 1140973581) (lf 1140973581)) (node (lf 7583703057) (lf 819254) (lf 7583703057) (lf 7583703057)) (node (lf 13893198023) (lf 1022435872064864268) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 87970996813846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 17046683655) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 1035922479140667422) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 1022438072698765348) (lf 14564384967) (lf 14564384967)) (node (lf 14020088513050675347548) (lf 6789149504627947126816) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413499043) (lf 113258623778870) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 9298167914032467279916) (lf 8523341855) (lf 8523341855)) (node (lf 1843415) (lf 96766418878476) (lf 1843415) (lf 1843415)) (node (lf 3195173) (lf 855775194034716710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384593) (lf 3277145) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 16107044894) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512069) (lf 9298194953222417596492) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 5682272796012252938260) (lf 1958115) (lf 1958115))) (node (node (lf 792721505079378060) (lf 1105950) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959857203) (lf 116561923440716) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1022438071222370318) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7305757412386998288406) (lf 958547) (lf 958547))) (node (node (lf 10404224882845061103626) (lf 810742499852582956) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178115550791936065562) (lf 918836583665713182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603545) (lf 1022421581634715708) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783935) (lf 8117414157129253093408) (lf 17114783935) (lf 17114783935))) (node (node (lf 783718705347707014) (lf 1135009369605242938) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139650796044462) (lf 9298086850338686091310) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401323098192) (lf 8117234003248553295886) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522863) (lf 11811815472) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 972880879511273532) (lf 1204359)) (node (lf 11879653541) (lf 1080980466318344197) (lf 11879653541) (lf 11879653541)) (node (lf 14161584323) (lf 963872580610506806) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 7305604285601620901902) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3408231) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 112161863598126) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921869) (lf 9298239993616737894484) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 8117414150532183326740) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981059645284720644) (lf 13825064967) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025196665124454420) (lf 131955623329876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 1022435872735952918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564533) (lf 7010483408616565243930) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 95666437537838) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 1080980466318344222) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272217) (lf 1007696) (lf 15101272217) (lf 15101272217)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3260743) (lf 8117540274411494113342) (lf 1220741)) (node (lf 12550791339) (lf 1135030260460388448) (lf 12550791339) (lf 12550791339)) (node (lf 954873085387358340) (lf 7600977394952135344186) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273498697) (lf 8117315068041846112270) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 43432789811215) (lf 3359091) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 123157382692916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629901) (lf 1022399588180606988) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 7969687076654419230742) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 15435874309) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846777897163456660) (lf 16912449636) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 1022418281220735008) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 7969849208440028119066) (lf 16577798329) (lf 16577798329))) (node (node (lf 11476967587) (lf 927840488210939956) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 9371729710346070769708) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12839492374438441812044) (lf 675616915288408076) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 3162395) (lf 127554355527716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598057) (lf 3391829) (lf 8560262136579375169606) (lf 598057)) (node (lf 90673421238057828838834188) (lf 11543085086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489704943750) (lf 9371954898024021098554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007725) (lf 7305793436785970806798) (lf 1007725) (lf 1007725))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 17046683702) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071970524325265550) (lf 1022398488803180558) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488242360368) (lf 91269531746326) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84628054252200188107210772) (lf 102263507337246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639465) (lf 1008901980485435422) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 1022438072832983078) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 6789194540624220913696) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 810740302977712260) (lf 123154362794038) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 34638576082975) (lf 918829986595913774) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114603735) (lf 104463000387596) (lf 17114603735) (lf 17114603735)) (node (lf 3162407) (lf 107763280150566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646761) (lf 3277149) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 9298113889528636407886) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 5903651739295679725588) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 11678048302) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 126457528238156) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 1022405086275698708) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 855766397941694486) (lf 974899) (lf 974899))) (node (node (lf 12550627467) (lf 918828887084204037) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 1008908577555300382) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332377) (lf 15235252284) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 7969849211738563002400) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583015338118) (lf 112159112331340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228325425) (lf 8855446057362144362542) (lf 4228325425) (lf 4228325425)) (node (lf 1585320401054597152) (lf 6124994650483552600078) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 7010609525898806263864) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 8117423177522647384120) (lf 548871)) (node (lf 7046766631) (lf 963883575726948357) (lf 7046766631) (lf 7046766631)) (node (lf 4094042145) (lf 7527109350565335220276) (lf 4094042145) (lf 4094042145)) (node (lf 123709823844512) (lf 7231799294908138962958) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349391) (lf 116559775957036) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996939) (lf 9371954909019137376334) (lf 5167996939) (lf 5167996939)) (node (lf 8389533805) (lf 7010483405318030360596) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403111059) (lf 442373) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 117661569302606) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1022425976996937748) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 891795194960723990) (lf 2023651) (lf 2023651))) (node (node (lf 18144022421519) (lf 963864887183458348) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276699) (lf 954875276826345502) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 15235317828) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 8117459193125526880288) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3473729) (lf 120958896275516) (lf 1597579)) (node (lf 15637881001) (lf 1008923973201428566) (lf 15637881001) (lf 15637881001)) (node (lf 46734412161093) (lf 1135019264605519926) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 6789122473134578204686) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 11677761582) (lf 131403519221927) (lf 131403519221927)) (node (lf 59929625468997) (lf 8855473100950141190230) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 9932767252) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 14228185172) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995749) (lf 126458199326806) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 1022408385213284378) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 8117288053041151606810) (lf 8523800631) (lf 8523800631))) (node (node (lf 6509830161) (lf 963865986695086126) (lf 6509830161) (lf 6509830161)) (node (lf 8389107757) (lf 1135024762163740702) (lf 8389107757) (lf 8389107757)) (node (lf 14832787659) (lf 15571116136) (lf 14832787659) (lf 14832787659)) (node (lf 3178773) (lf 792723699739787300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3359055) (lf 8117459212916736180292) (lf 188423)) (node (lf 26941055131661) (lf 138547391594596) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834057990211) (lf 7822347331036307374138) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282128667113555558440) (lf 96766553096206) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387275) (lf 3539315) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719405) (lf 139650057355316) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 1022413881831981068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 6936696430122569564182) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 138554572243056) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788998) (lf 1022435873407041568) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16510550200) (lf 127553684439066) (lf 16510550200) (lf 16510550200))) (node (node (lf 1351717) (lf 1035926879402246196) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 9371864818334892130348) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 87970325725196) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 7010591501604692099110) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384583) (lf 3424599) (lf 1044953867785797712) (lf 1384583)) (node (lf 103915460059301) (lf 13690830878) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028807) (lf 9298113888429124780108) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 972855590743834638) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 123157785346106) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192783) (lf 1022408384407977998) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 96767089967126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780629) (lf 9060515870) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 102258474139678) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430036119) (lf 11811971120) (lf 14430036119) (lf 14430036119)) (node (lf 139104060407996) (lf 6936804522011184791584) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 56628540153895) (lf 139646903238710) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216607263) (lf 1144009971319881774) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114521807) (lf 9395896332) (lf 17114521807) (lf 17114521807)) (node (lf 3457325) (lf 103365904662576) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 120958627840056) (lf 548899)) (node (lf 3825606697) (lf 113258623959118) (lf 3825606697) (lf 3825606697)) (node (lf 1441185969645944864) (lf 954862083760619572) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1892579) (lf 8117243010447808053262) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3375461) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 126455380754476) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 9371981930616901648462) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8117306064141126238228) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 12483338298) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 131955220676686) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1022401787874983958) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 990874387568263190) (lf 1859763) (lf 1859763))) (node (node (lf 34636696870935) (lf 1080958476085460997) (lf 34636696870935) (lf 34636696870935)) (node (lf 855787295844155546) (lf 1144026463994478622) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384921) (lf 1044959921408114758) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 10738073632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 107764890763326) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1080981567239487574) (lf 3959808043) (lf 3959808043)) (node (lf 97926681079912863791333380) (lf 1135023662652096566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 7305631307199385174030) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835723) (lf 3539307) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 139649654702126) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 9298194964217533874272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 5903651740395191353366) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 15033204832) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 124804905173018) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089207) (lf 7010555466210603302938) (lf 2089207) (lf 2089207))) (node (node (lf 15033704600) (lf 1080959575597105157) (lf 15033704600) (lf 15033704600)) (node (lf 139100906021045) (lf 1135030259721961502) (lf 139100906021045) (lf 139100906021045)) (node (lf 120960373571738) (lf 78074720927756) (lf 120960373571738) (lf 120960373571738)) (node (lf 3293461) (lf 7305739405685070168100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3490127) (lf 118760409858116) (lf 1237127)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 9298086856935755857978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 7010609502809062080526) (lf 15638257865) (lf 15638257865))) (node (node (lf 927837190414786694) (lf 3219847) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703087) (lf 14227767350) (lf 7583703087) (lf 7583703087)) (node (lf 12322920481182758551622) (lf 1022424876948422668) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040714415) (lf 720658409120333846) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893719) (lf 16912539772) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407757334) (lf 927836086473162782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419007622332438) (lf 1022408385884373028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040507) (lf 7010501426313609642016) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 102263507337270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 9298113870836938735660) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218701) (lf 90169349013516) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277089) (lf 101166210285606) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384581) (lf 3178841) (lf 120960775323736) (lf 1384581)) (node (lf 103915728511117) (lf 15033171998) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973352521) (lf 9298167931624653324364) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 118756785979406) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 245765) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 138550948364346) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901283135817486237712) (lf 78071970005006) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506990739632) (lf 8560117995003019984918) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14563942553) (lf 139647037456414) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 123151745204254) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 124806918438968) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141374) (lf 7010609512704666730528) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88859811120685952352403462) (lf 1035930177802911802) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17047216314) (lf 8855355985369596788782) (lf 17047216314) (lf 17047216314)) (node (lf 53332555800609) (lf 5534689832924518449166) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440943) (lf 882802289357127728) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 8117450201319434911804) (lf 1335429)) (node (lf 11879653543) (lf 116554944118789) (lf 11879653543) (lf 11879653543)) (node (lf 97322144410151951708749891) (lf 918836583665713206) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 6936669404126758780942) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403045515) (lf 3506533) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 98967723868206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663171) (lf 1144030862041186388) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 7231952420594004721684) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 13691314252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 123159530176596) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 1022425977131155478) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 127553416003606) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551816850933027127310) (lf 1144008872278605868) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4094124085) (lf 1144027563506122782) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 127558583386192) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 6789149506826970382372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3342661) (lf 972881979022901310) (lf 303109)) (node (lf 12550774955) (lf 1035951068523839584) (lf 12550774955) (lf 12550774955)) (node (lf 117111747322053) (lf 1135030259721961526) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 6789149494732342476814) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891447050372) (lf 3457393) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 113261777895476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 9372081023002843512934) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 7231817313704694988822) (lf 8523735119) (lf 8523735119))) (node (node (lf 47832447049751) (lf 1089636) (lf 47832447049751) (lf 47832447049751)) (node (lf 846777897163571348) (lf 139653010145376) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 972894631594852500) (lf 1022407286104293408) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783959) (lf 101165404979226) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 98964972421172) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 1135033558256893982) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057741) (lf 81373255860236) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227927) (lf 7969876235535350530084) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3260753) (lf 990900775847329862) (lf 204817)) (node (lf 90671650296583557193433100) (lf 1144046255204073477) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486430125394151096454) (lf 1008908577824047162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110232232) (lf 7969849201842958352398) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731791) (lf 3441021) (lf 2214731791) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 15435874358) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893197967) (lf 1022438071088152588) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992464) (lf 6789149499130388987926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 17046757502) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813353) (lf 1135001672419213342) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577667287) (lf 1044959919126413348) (lf 16577667287) (lf 16577667287)) (node (lf 14020088513050675347516) (lf 7010510433512864399392) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413531813) (lf 116557158711350) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148527) (lf 9371954890327439704108) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843407) (lf 7231952416195958210572) (lf 1843407) (lf 1843407)) (node (lf 3227941) (lf 7969849215037097885734) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646737) (lf 3342681) (lf 1646737) (lf 1646737)) (node (lf 130304812884133) (lf 16912449566) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270279) (lf 9371981929517390020684) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 5903633724897170210836) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 15234875406) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 8117414151631694954518) (lf 958515) (lf 958515))) (node (node (lf 1270031589404983306) (lf 94561624227845) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 94905178124557991190806554) (lf 927843783054671902) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348809) (lf 1022424880169648188) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114718399) (lf 103364830920736) (lf 17114718399) (lf 17114718399))) (node (node (lf 8486285992611741450374) (lf 1144016568860000314) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228358201) (lf 9298113871936450363438) (lf 4228358201) (lf 4228358201)) (node (lf 12986944727638820388896) (lf 81373390077966) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244337) (lf 118759067680816) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3244349) (lf 990895278289190972) (lf 1335431)) (node (lf 12416524453) (lf 1080980467727859796) (lf 12416524453) (lf 12416524453)) (node (lf 13624729795) (lf 1008908577555300406) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 693632413309550606) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3424615) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 113261375242286) (lf 105015240155307) (lf 105015240155307)) (node (lf 42336231399437) (lf 9372026969911710318676) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 103364025614356) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516071190675) (lf 13825531982) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 138552693194836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 1022438071759241238) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852433461) (lf 7231844337501482516506) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214846489) (lf 837765197128482862) (lf 2214846489) (lf 2214846489)) (node (lf 68723570860085) (lf 1135023662652096542) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265118743802991411352) (lf 1022438076188426328) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3211535) (lf 91270471270436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3342663) (lf 118760007204926) (lf 1351813)) (node (lf 11745452171) (lf 1144037459715145824) (lf 11745452171) (lf 11745452171)) (node (lf 954875284410613892) (lf 7822338323837052616762) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498665) (lf 91268994875406) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 43432789794827) (lf 3391859) (lf 43432789794827) (lf 43432789794827)) (node (lf 8781505959783715618958) (lf 12080414772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097464516) (lf 1022401787203895308) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114734831) (lf 8117261029244364079126) (lf 17114734831) (lf 17114734831))) (node (node (lf 83573018345606) (lf 15436128358) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638441930791) (lf 17046683748) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587207) (lf 1022420480244023328) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577667257) (lf 104463939911706) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013838499) (lf 927840488345157684) (lf 12013838499) (lf 12013838499)) (node (lf 138551150149804) (lf 8264952087519248678956) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101305045) (lf 82472767504396) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 6789194543922755797030) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 118760544075846) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 11677319198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 882783597659455502) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849705) (lf 112162668904506) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412365) (lf 1022399588314824718) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312604388730732592) (lf 6936768487716607623190) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893333) (lf 112159246352414) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 1135002771930857502) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 1044959919260631078) (lf 14430134471) (lf 14430134471)) (node (lf 139104127525053) (lf 6936768493214165762080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 810742502000967812) (lf 8926298166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216705583) (lf 927837185984872494) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603727) (lf 7305793435686459179020) (lf 17114603727) (lf 17114603727)) (node (lf 3309863) (lf 7010591507102250238000) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7379454317793767374980) (lf 3342685) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 11543167020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638143177) (lf 8855401038958056620110) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 84672327663636) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 12080021509) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 131955086458956) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 1022407285298987028) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 7969849206241004863510) (lf 811091) (lf 811091))) (node (node (lf 102264984453258) (lf 918828890909671468) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399648939) (lf 1080966172666970142) (lf 103916399648939) (lf 103916399648939)) (node (lf 103971162662587912732344344) (lf 12617474108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3416479) (lf 8117423164328507850784) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 1035940073407561804) (lf 1384489) (lf 1384489)) (node (lf 4228325409) (lf 9298167915131978907694) (lf 4228325409) (lf 4228325409)) (node (lf 15101305049) (lf 6493929531958414721038) (lf 15101305049) (lf 15101305049)) (node (lf 3424565) (lf 846777890384609336) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 104465953177656) (lf 155659)) (node (lf 3288670245) (lf 1008919575154917454) (lf 3288670245) (lf 3288670245)) (node (lf 3825606689) (lf 8264979113515059462196) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 7305586271203111387150) (lf 827491) (lf 827491))) (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994343) (lf 117659287601196) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893214411) (lf 1080977167783592014) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 87970862596116) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 1089590) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 123159127523406) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 124804502519828) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 7969885235038023893014) (lf 2023635) (lf 2023635))) (node (node (lf 34636831121431) (lf 94564711235589) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911211163) (lf 1008918473160097822) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 124807857963078) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 108862389141536) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3522881) (lf 127555966140476) (lf 1335443)) (node (lf 1400875) (lf 1008923973335646294) (lf 1400875) (lf 1400875)) (node (lf 55531042054213) (lf 1144026463994478646) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 6936696425724523053070) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 126455514972206) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 9372026971011221946454) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 118757188632596) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230218758660702340) (lf 14362001413) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996995733) (lf 131955757547606) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530389) (lf 1022413882771505178) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 87971265249306) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756950164884619280) (lf 1008901983103090734) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570810925) (lf 123152013983774) (lf 68723570810925) (lf 68723570810925)) (node (lf 1728715) (lf 5534662810227242549260) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 8560081973902582349860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3408207) (lf 8560181070686570725444) (lf 319495)) (node (lf 24741897609229) (lf 139646903238756) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687948871) (lf 7896134307331279798330) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960214593576) (lf 7010591488410552565774) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113811198713999) (lf 3252619) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688749) (lf 12482723894) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097415308) (lf 1022418279878557708) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 7010483406417541988374) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 16912449541) (lf 1677910037) (lf 1677910037)) (node (lf 93694038668630720082395158) (lf 139654083887216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419557713788950) (lf 1022438072430329888) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 135255501242552) (lf 6125057710773940551712) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 55528357437477) (lf 1080962874132037637) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 7896134299634698403884) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 7305649320498383061004) (lf 16980353229) (lf 16980353229)) (node (lf 3178785) (lf 7231952430489609371686) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646727) (lf 3473751) (lf 14496235600) (lf 1646727)) (node (lf 103915728511141) (lf 13825064990) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 8855401037858544992332) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 990869989521752078) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328744) (lf 12483067962) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192781) (lf 1022418280012775438) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 7010591492808599076886) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393365) (lf 131948911771653) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 112155286749214) (lf 1531963) (lf 1531963)) (node (lf 16577650839) (lf 15235153968) (lf 16577650839) (lf 16577650839)) (node (lf 2089087) (lf 7010591498306157215776) (lf 2089087) (lf 2089087))) (node (node (lf 56628540203047) (lf 918836587491065914) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866543) (lf 9371783754641110941742) (lf 140200551866543) (lf 140200551866543)) (node (lf 139653010866382) (lf 118756651761676) (lf 139653010866382) (lf 139653010866382)) (node (lf 3506477) (lf 7231979457584931782704) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 855787288662622268) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1080977169192976462) (lf 7046832169) (lf 7046832169)) (node (lf 1441185969377509408) (lf 8855392017465150701620) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1859779) (lf 82472901722126) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3391845) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 131952938975276) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893198019) (lf 9372026966613175435342) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 7010510426915794632724) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 138552290541646) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 1022405086409916438) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 10066984982) (lf 1728691) (lf 1728691))) (node (node (lf 34636696870927) (lf 1080958477495304236) (lf 34636696870927) (lf 34636696870927)) (node (lf 846779546229620890) (lf 1008919572671741982) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709622493385) (lf 15235334214) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 118757993938976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3227973) (lf 7969885257028256448574) (lf 1089541)) (node (lf 3959775267) (lf 1135024762768031830) (lf 3959775267) (lf 3959775267)) (node (lf 97926681115941660810297348) (lf 1144030862041055286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 720654011073822734) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 12080037940) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 9372081019704308629600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 6493947550754970746902) (lf 8523735143) (lf 8523735143))) (node (node (lf 47830836387863) (lf 15033475168) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 126458870415456) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1022438072027676698) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 792718202181648410) (lf 2023655) (lf 2023655))) (node (node (lf 15033704592) (lf 1080959577006932014) (lf 15033704592) (lf 15033704592)) (node (lf 139100906021037) (lf 1144037459110920222) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 6051198665889813790732) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 8560118002699601379364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3178833) (lf 120959433146436) (lf 1368199)) (node (lf 33538393350157) (lf 1144040758115811430) (lf 33538393350157) (lf 33538393350157)) (node (lf 127007486189767) (lf 9298113878533520130106) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257833) (lf 8117414147233648443406) (lf 15638257833) (lf 15638257833))) (node (node (lf 927837190347636870) (lf 3375485) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583703085) (lf 14362001462) (lf 7583703085) (lf 7583703085)) (node (lf 12322920481182758551566) (lf 1022425976460066828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9372026984762097385646) (lf 7969714098252183502870) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797333) (lf 17046683653) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 963864884028997662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384979) (lf 1022424878559035428) (lf 14564384979) (lf 14564384979)) (node (lf 1007675) (lf 8560027928508030550048) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 102263641554998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 9371900847131911159852) (lf 4228243487) (lf 4228243487)) (node (lf 139103053717709) (lf 7010510422517748121612) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326241) (lf 103365233573926) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646725) (lf 3211609) (lf 127557845188696) (lf 1646725)) (node (lf 130304812916909) (lf 819230) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047094345) (lf 9371954907919625748556) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 120955809267726) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 1089566) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 124804099866638) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 101165136543766) (lf 974965) (lf 974965))) (node (node (lf 14564139161) (lf 783720902088310828) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 138546787041310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 1022438074040942648) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884832075838) (lf 846764696245076000) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 127005338443943) (lf 1080966172666970117) (lf 127005338443943) (lf 127005338443943)) (node (lf 139650796044462) (lf 9298077843139431333934) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555735073) (lf 5682263785514463297550) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457327) (lf 107763951239216) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 107764756545596) (lf 1597573)) (node (lf 12416524455) (lf 116557158842452) (lf 12416524455) (lf 12416524455)) (node (lf 13356277955) (lf 927843783054671926) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 7010456380421731205134) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476787339) (lf 3539301) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 11677384750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663115) (lf 9298194957620464107604) (lf 1663115) (lf 1663115)) (node (lf 16980517101) (lf 7231970434992514236436) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182981044251920580612) (lf 13825064965) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337380) (lf 14227898452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045589) (lf 82470016516118) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566517) (lf 6493974574551758274586) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551816850933027094542) (lf 1144008872412823596) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4094124077) (lf 1008922871206674462) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 811088) (lf 14564368537) (lf 14564368537)) (node (lf 3260685) (lf 7010510435711887654948) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3162439) (lf 990896377800818750) (lf 565253)) (node (lf 11611234443) (lf 1035951068658057312) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 1144037459110920246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 7010510423617259749390) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793800333) (lf 1022395190134030348) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 7305604289999667413014) (lf 8523735087) (lf 8523735087))) (node (node (lf 84022336846697872777953286) (lf 819207) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 828761849185206420) (lf 15435874404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990909030104334484) (lf 1022408385615937568) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 103364428267546) (lf 16577781975) (lf 16577781975))) (node (node (lf 2886000675) (lf 837768495663366196) (lf 2886000675) (lf 2886000675)) (node (lf 138551150198964) (lf 1144046255204073502) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718556749) (lf 6051207673089068548108) (lf 68725718556749) (lf 68725718556749)) (node (lf 3277079) (lf 8117450188125295378468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3342673) (lf 1044943972181082182) (lf 335889)) (node (lf 90673421238059478307651620) (lf 1144046255673950320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 8855446063959214129210) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 8117423154432903200782) (lf 909421) (lf 909421))) (node (node (lf 3288473615) (lf 3473789) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526761) (lf 16107044918) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 1044959917515800588) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 7305658333195195957270) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 95666571690014) (lf 5972959257) (lf 5972959257)) (node (lf 3825655849) (lf 1144008871808172062) (lf 3825655849) (lf 3825655849)) (node (lf 14564384919) (lf 15235055652) (lf 14564384919) (lf 14564384919)) (node (lf 14020088513050675216444) (lf 8560036935707285307424) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6641602578041397330052) (lf 117656670355510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576148511) (lf 9371981911925203976236) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089185) (lf 101164465455116) (lf 2089185) (lf 2089185)) (node (lf 3260709) (lf 8117423167627042734118) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384601) (lf 3195229) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 17046683678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 9298239989218691383372) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 6789077440436839301140) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 123158993305676) (lf 3691405347) (lf 3691405347)) (node (lf 14430150867) (lf 1022399588717477908) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 103364159832086) (lf 974947) (lf 974947))) (node (node (lf 10404224882845061103626) (lf 94566925910060) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559987) (lf 954865381221548062) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287348761) (lf 124807186874428) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204243271870) (lf 7305766425083811184672) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1035920284480454790) (lf 963882476215304197) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228358193) (lf 9371900848231422787630) (lf 4228358193) (lf 4228358193)) (node (lf 1585320401323098144) (lf 5682272792713718054926) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309873) (lf 120958090969136) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 12617121852) (lf 1597575)) (node (lf 15637749925) (lf 1135023663256404052) (lf 15637749925) (lf 15637749925)) (node (lf 14161600707) (lf 1135009369000722486) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127239) (lf 8117261024846317568014) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 116559910174766) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 9372081013107238862932) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 7969849205141493235732) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136283283) (lf 14227767301) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447603) (lf 139652204838996) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726246480931749908) (lf 15234940950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 7305631313796454940698) (lf 2023543) (lf 2023543))) (node (node (lf 2214846481) (lf 918829990421299246) (lf 2214846481) (lf 2214846481)) (node (lf 68723570860077) (lf 1144030862041055262) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810643) (lf 15235481688) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 6789194542823244169252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3375437) (lf 120959030493246) (lf 1613957)) (node (lf 12550758563) (lf 126452763508836) (lf 12550758563) (lf 12550758563)) (node (lf 954875284611965060) (lf 8265060181606887161914) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62129454243913) (lf 7010555459613533536270) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 43433863667727) (lf 3424627) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 126455917625396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990904631520952460) (lf 1022405085738827788) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194319) (lf 84672461881366) (lf 16175194319) (lf 16175194319))) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930775) (lf 131956831289446) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 1022421579755667488) (lf 48934106587159) (lf 48934106587159)) (node (lf 15638143161) (lf 108861986488346) (lf 15638143161) (lf 15638143161))) (node (node (lf 11476983971) (lf 954862085975212084) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 1144008871808253996) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 6493974566855176880140) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 8117360117232259432486) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1106053) (lf 3473749) (lf 120959567364166) (lf 1106053)) (node (lf 97318390292645) (lf 12080021534) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 927853680135880780) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 891790796914212878) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849681) (lf 113262180548666) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434573) (lf 1022401787338113038) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 7010555464011580047382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805780631) (lf 113258757996574) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 1144009971319816222) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430134423) (lf 15235072038) (lf 14430134423) (lf 14430134423)) (node (lf 16980476124) (lf 7010555469509138186272) (lf 16980476124) (lf 16980476124))) (node (node (lf 810742502202318980) (lf 126452763508790) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 69823216705567) (lf 954858784151748654) (lf 69823216705567) (lf 69823216705567)) (node (lf 1761487) (lf 107761535320076) (lf 1761487) (lf 1761487)) (node (lf 3326247) (lf 828759093828583472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 102266124582956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1008919572940324942) (lf 1663051) (lf 1663051)) (node (lf 1071986468854513834) (lf 6051252713483388846100) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 138552156323916) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 1022408384810631188) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 8117423158830949711894) (lf 811059) (lf 811059))) (node (node (lf 18144022454295) (lf 927836086473162757) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399648923) (lf 1135009369000722462) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691760790363645214744) (lf 124807321092158) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 104464342564896) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 1080976069681348684) (lf 2751782949) (lf 2751782949)) (node (lf 4228259873) (lf 9371954891426951331886) (lf 4228259873) (lf 4228259873)) (node (lf 15101304993) (lf 6789077437138304417806) (lf 15101304993) (lf 15101304993)) (node (lf 3473717) (lf 103366441533496) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p34589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x732901c89111922352900d1e323c21d128ffc86d0f63232c3d851fd8b3601f28f0c16b23c122f646988bd0e0547ae0d391eb0f6947ee8fb811723f321bc3d3c8cd0f4d47de2348582a3eb47943c351f381ee04e287ec16302791e4e87e8792a3e30d2c8f7c8e3100f232440348bf919222fc38147fb91a61fea438c8c710e147b6465879aa3d7231c3e54c1f878e0f3460f46238e421abc26d84410ee2448c31151e9a366205a8f3c85123cb23343c951e382da4786078807ca3bf1e4c46687b2946328c4519807ca3bb01740e787d38fa61e1a8edc5830f1701743c58872a3b3017427891d3a3a61e228ebc46d02ae17c42c184f123ab21c48e9c8c710a51f5646387d49493291c524807ca3a3420420451cf82de01f28e6c22b073e0dc28e5c2db0d820aea8e4c14b02b2151a8e3d1950b5a19fc2838505046e08cc01651c5883e105c29851c38d260e943ac51498d9645228e0c7330d861dda8c9c72b232546fe2e2875ea37b06842fc517da2fa1dda8ddc54d10cb232443251b9911621328dbc829103546d640491b3916e227a88cc74f07b244628d8c6b9017e46be1628294a35b1d3c17a83d706d946ae2288630a353237440891a78e9a1dac37d836ca34b233c46f88dd0ed1468e85e88cea3431d3c1e09118a33f44ec33f519d91a6220a422c8df1089447e304911ea3370f4c8ba51998e421abc3b4519781d6032a8cac6790e1616b28c9c135069d46462238622a31f0c1429884330059463631c86d6a3171adc3b75189874a461e162840ca30b121c25e518388f601f28a0c48b09f2170c2d6507b835e0e3c83d830522811eee46587baa3031e2c02e41af8cfa08fc12081ae915322a44698846901f21fc407517f8d321b8a8bec709071145ee3548768915722ac33451798d3645de2489152a2eb1d2c391876c8efb1df4468517389be1b628b8c7130f071e0c4678754a2df08ec33f4493892621928b6c70f0a651dbe3a6876ea2d709040bd838ea2d301d403c81aaa2cf0f9c17351658d6a1dba8b1c74b0d260e941628759081a458646888d3104542de85b8844a2bf1afc7ab48898e4a1db23bfc77f111145760828142a2b71aa48acc7250ed1455e2b78546a2971a4c8a5876885d313ec27e802c85cf0ba403982e6a2ab1adc3a6872507c21daa8a9c6bf0cfd124e46488e2891f124c247802ca2a31d343a9914f8fe645363a687210d5e1daa313c6090c4d452e3f98758a2930f9c3bb51478c1a18440fa48a78f06229c33451458cd2233c46f88a6a2830c1c24b9140a28702740bc9141892a00b2246c48d091200b289fc3af0d3e09e289ec2cf0dad448e89188e2a277183c308802ca2731c8c3b4513791ae210645b8840a26b1b5c899c8d111a622ca898d07f116144be3508f56a25b1aa4895c74d0ed544a616786d8a24f07040fd47f3a21e23723c0c7810fe5449620083488fdb1fb4891c8c9113944861168292a10b4214334511f888e189a88ec89f116e219a88dc0ef05d5446617a836ca22f197c33386d9050a133a88ac667099d444e27a85448ed31d343b451118b961d7a41fc8dd11be20fa796c0cf019a025407480eb1ebe3b7c0bf8f2ca21f237c46747ef916e1fba886c7ef116e2392885c1f30d8e07da884c04f03e61b1c866510780ba20343c5c8af0f1518ae20b8454854b013c31582a503e9441601e82130372076a881c0f1036544060278215054207ca058c03904da02c287fc7a721fb23343e450fb8206040438850f985fe0e2287bc54f0aaa1c4287ac03b02ce01f2879c62d08ee158a83bc1b903b11076028841d090e114a269c4d320ee115c20b84bca0ef11cc25e44d389a641da7abc2350cfd3d3e36284870cfd000600480010a2a10aa7a3cf471eae07fc7a74f47840a082c7a34563809e158a878c04f042e01f2877c0ff024543b60be83870b5619fa875c0ff02ce048a874c2310d42439e245867e8ac707dc01584568abb158c2ae8710a1cb05ac0d450e380a211dc03e4f939f261b4c7c650e184da0bb286fc27321a143761958364a1b703fc1978122a1b3434405990d78d4209e286ac37b02f9434e07681a8a1a300e405847d3919a1f4a866c2132199433e0b581b0a19b013c0dc81f6a197013c10a81f8906f232c41b50c98e9a1c941f18770a18f430c3ad90c5919e1e0c40888bb06da199438150c38cb2197c381836d117e232440a50c180e2167285fc4f50ade151285ec8df102142ee3a682f50e4a0dd484c876aa17342842f950b791be220285ac4dd090212b2859c4dd0bf14246303871b0d1e4242858c353081542be17f8338a15b15bc2f950ab8f6a231c3cf50a9891616b2853c69d0ec94296474840d104f1e0441350a388f21d02850d07f1101427e09a8192a13b1d6432f836ca1371c5c34983a70ea9425627c85ac90271d3484a8783119e422c409877d11c21db43b786ef0cae1d52845c36f0dea422a84cc8e1212f234c40950958e9a204446e836f0df61db2849c2f306d942460e5861aa11f10a480a508d89ba17ca845c3710cbe1d52844c79b1196213a843c74d0d6e08a43b5866911c2421646988a8a1070b1435b83d108121dac840c82120ff237c46e507d8efe239a83dc5ad0e1e0e3a83cc5b10a3106be2d685050a0e00b20d6c1ad00e206ba83bc41d08b541d62408447099941ce038807705d9) (ReplayFast.packedGroup 6 0x62c78e4f259e4a3b440c58e309f8f29d40d08b329e5316543a04a358d7e1ba2518c81b1052489a512c74b2461258630486b30e5225824fac68b13b31c4c4b9c22d12b70f744ad48d1a33a23424b0c1e70c49256e35b89598e96443a3f6c7ed0525227e389868b0eab1d2c3aa48118c1a48f23b5c72d2425017e3b592210d82252444f896100be20444f5898904560f1c4ee9119103620a4474914d147e237632486e29023252402f876b2442227c345871311ba204444cc3cd078e2732408c9610e961a2c3898755119e237c408803d007e453c7d988990c92410246ed22112c21d2c3aa88cf11be20441df914f1132183439791709133258444c898b244627b202fc9490ed6488444f896100d601a401c803d00da01bc46e872d24260efc02f89eb13ba26244b192231022237c41085d7146206c44b9405f8ed62524910889f11ba1cb490983bf12c21d2c0358069007200f4345871300be17a40d88755119e234446f88d31022208c4ac88f5244625cc4ad4959807200f44bb895912e706847e3840d049a37124b0c3a5073225e202fc9490ed6488444f8fdb12e62374396921313b22584009806b00be04f400b806f13ea1c348b885d70bc6178451a8453140e2894223813507723bca4fac03b007a40a24b0c5d712c127662eb89d891bb1d2c4fa8a47132a27941cc868b0e2623724b9c74b138226dc4b9868b0e260e644da88dda462488a44fcfdb0ed6252401d803d0476227c8f4895111ba0bfc19b8351245a24d49108f29079a0f4c4ac4f298e961c4c345875511a2234c4118039007a00fc7d98ddb229e1024820824d1e5148b601e82ff00760cdc1a883bf126a1d2c34587130eaa453c46888d3104610241609237127923764a4876b1fb647a44a8823b113e2704345871311ba1cbc4e19243136923764a4876b1fb647a44a8823b113e1d2c4e087130d161d5446788df11ba01ac03689b506ca0f343a1914d0c92270a8f4c72d22911ffe3ff87e5916e1f927edc76b00d60c2c036836512920e8c91083bd1fb545c636086490c660a8491b4fdb807600f47e8cfb11d3a0c4c7ff4fc783423d42794c6491315293e40388d48ed71dac52788f8913f00e401e8393074a3e5c44f4a4f80be01b48a3860d120e48b46af489f84fe25ca3c1c60103611dae4a48f290f06227c3b3805f002a01b491981f307d648f47ec876b135226744d5868b0e260e648a7476b8ed60e644f681e713991dae35b874b11321c940f3876b147e23743459170913f1e0c02f801500da07cc91e889f079a0f444cd489f80be01b400a81f3113e26a44d589990d161c4c7cb8393229d227e3a5803b007a227c4e189df05fe3e5c392833707260eac1a890831315227e35b8721229a239445b889f1f8e3e5c1c98a4e9f8f27044da81e71fb53e5e01d803d215d293e8a688e5116e227c39086b71132079c7ed8934913327743898fc68f071e0c02f806d002a07cc91e923f00be01b400a81f3007a00fc4f289b3148e293c1f589f50792181c359872903ce3f447cb8399045a184c8d091e90c491e0e4a888f900be1af4036801503e648f4034803b007a241c47f82ff06720e4c1d582e50dca18dc49e89350e261a2c303874b0d661ca40f386250f062262794c94900be005403681f3247a49047945245a102102a920c06b061601b41b2805f00da00540f98717074649044d4899b13561a2c921c3cd229d49061d1871707a23f1c1a9922d1f993f1e4ee89df0d16453a794c05f00da00540f9923d00d601a47948fc70bae06c27e3c06b061601b41b2805f002a07cc4f289b3148e3f1652783c905e20d4c30386b30e52079c7e383490c6e202c312882911413ca602f806d002a07cc91e806b06160d94794923f13ca0fac4d98a4f07923f1291fc72d07d2484a916c1e7127946a611691a08eaf1d2c3ab5093845a424a794c05f00da00540f9923d00d60c2c1b280690026004491682e523521cb435e92130dca18dc06490ed1e5226a44cd902b12dd46a68d48a46a45b017c036801503e601a401c8011007a08d413f89510e5a484c1bd80c911f23ca6483893d06a6079c7a98f29245a38d291ec6490e5e483a91dc2610cfd48e691b81e105820a4a91bc649246b1aec37251a980d201b4172803d1366265416281cb1f51443e3aa910f2351410682086132059212e45b884aa4670f441e3899ca4631e0c408522f91b6209c204522d830223ba8a7c74b229e1d528fdc51323f548ae0f082b6a057072c815521f8396487a914c3090e213f160f383531f89489e474914ca36b46d490e52258e5a0fb2815c68f0c0e1c6c1d082f106a6185c18b8893912622dc3ff502987720ce277cd02b2052150477c522384560e5c8d05221807200f416d823104f5487e38d86070d1e0b1411483a10c2e095c44888c90fc548261629208a43b0bc41a98348a43719dc37452198fde205a3f5c8df0fd535760ff8d5ca3eb47d402e521780ba47d405452158d7e1b8a909c6bd0eed484601c803d0dca19dc13d4fc7807a00fc7ca8fcb0c263f1a907c6bb0c65483685e8820a41716c48564fdb8c0e00f401f8f9d0c4a184c7ed520984520a4a44ec5890e81212644e88c91091481e45b8892a40b164429a479b8086232c3cd80c28f13231c3c4805c8f9f215c0d3881f0f9d13be27791d3a3a601723e9c05d0fa6)) (q (ReplayFast.packedGroup 6 0x17e295bc2ff0e214ad638a856f0eae4ace46885f6a56308ec1f851d3a3a613b2957c8e10efa1d4a956c68b0e261d4a955c097019d4aa611a90f8a54f08fc952c24105d14a8e04890d091071c54391856f110617da950c3d322c94a7e20d8436a53b1a4c1d28754a5370f7c115837121321db294cc4930a8d220e44188810efa41fc94bc7530cae1da294ac1ad1efd4a4e31b84410c614a4627c8530a51f1fcc3aa528d8d8e18c2945c1bd03ad4a2643088d8a50f105c22951cd8b6a485c26e91cd11b121a63aa91a306dd217e346856f0e3213d42d884290a3212a4420885e8f7321a43dc52858b9a4952941c5990c9a1d02940c4f70a6149fe0bf8f00818b08f406282baa4fb08640f9527ba1f60c8c09152798e2a485a93bc42b106a017293ac47508ee1d02939c4f9086a170c2985271812a0322937c74308fa1d12936c10524d7058409e5269844a1952933c22106c949962e58532a4c708143c4526182ce048a92fc095019d49761c9838ca4b743ec09150e18d1a438283cc4290ade13d438c9078827704ec92cc7b10ef5495e2e0875ea4ab1a743af5253812a465a928c0950195492e2c88748a48315b43a452178b6a47ee3488752a3e71a742e3875e9183137446051e18d3a173c3af51d7830217e28e6c77f0be542b62d990aca387173c21d51919c66061c707518f844619528a5c1050279445e31b8614a1c310a430a50dd8d161d6a86dc69f05cd436607580cca18f08a444850c3882e115a099c12f02661de43bd46238e9a188a85dc307231d4276024924aa12700c490b508b8d72445a841c74b229541d63a590c691bf1d2c84e48d3809647ea466c03921b1196e32d90c291971d2c84548c98e9a420a463c0e323ad2316393919089a7014426948c387b242ea460c6b120e922ee3a69240916f1d3c84948b5808a47ca457c22123c122b63a791cc91571d2c8e148898e9a2222452c16721b5228e10e90dc911f03bc87043718e9e0dc230ac6070c2904560198114839f00d40e741d1806a07420e6c035039910b601b842c885700dc215442f806e10ba053c031014d028e01880a2814b00c405240a9806202a209dc045027504e60228138826f011409b411980660462060c0430181030e02180c283d7011c0f541e9808e07a20f6c04703d9046e019811a886300dc21841178066045a225c04908951136024844c88930124224476d8e9a1db2312c6090c49216e469885a9117234c447478d91be1e32401c8df10051f0646f87c0906322bc41847d7915e1f5a3cbc8af0f2d215645788a28f4322bc3d0483b915e215241cc8af107520be463882e8f6b231c3da47a9918e1ea2414c8c71071056e414815a901720a44054801905220023f4c8290fd11f1641487c490d3222c434486191162182421c88b10851f0e44587c2912322dc4554415916e105243fc8b711691ff646487fc90bb232442e487d9192224240fc81f10f920d640f883490eb207c43a4857903e215a41ec81f107921de43f88a48fef21fc3fb47dd90fe1f723ecc87f0fb120b646688769057233441647bd919a1ef23bcc8cb0ef11f6e46587da8e07231438147b991861c0a3c7c8c10e051e3645d87028cd322b43344415905610520adc7b902b501763c7805c8f0f1e3402e47858f0e01723bdc78500b9003e3bd800e9037206c41488e9225545963a6916486db1d3c1b643758e9e0dd21b7c74f06dd0dce3a783728ea71d2c3a9475b8e961d6a3acc74b0eb1185e30386168c33181c30c461b8c0e186a923c04b248d489e34d9226a083183c82050fd809a43f28cbc04b232d483e306920ea49f1a6451a51cb8462472a893c04f224d0a9610a82a4a213084c884510b809e442a058c0ef016118ae028862aa27f08d489f515d809a4572910c6b5227141de1099076a1d700ec87550f3843243ca877c03b21dd07ce02781f283eb013c0fa41f7809e07da0fdc04f03f5115e028845688b7014422d445580a21152229c05108a51166028845883f3013c0fc41d9807a0762853c5c7214d02d601c80b4816700e405941c38c22070a210c60f084104a601d8128824b00ec09241238076048a067c04b019d18d63068634827f013409f4143809a050a0a0c04d0281033602580cc8193012c06440cb8096032a05bc039016d049e01d8126827b013409e412b807604aa319c60d0c6518c6306863083af00f40eb41df807a077a0edc03d03b5077601e81dc887300fc21c4437807e10da21ec03f087910ee01f843a887f00fc21f509b8e96426a8a3c69b244137360279146915322a4334424f849e092c6e6524d83423dfa920c3e524811de63bc800ea497118427751fb8192025c04cc0990cfd3eb622b860f083e1c42281c711021e3eb2280c67b048208fc38885010a0600b283ecf75203e17c48114fad8cf63eb2815c153006e47ea7d6c679013e44ea7cacf751ffe101c7f2484d86a640ac0e58fad0c423e523b8c74d0d6a133c3b8907d109949263828740a48f026406552438d1e072c12b51ab8e621afc30686492355490635987210ee148f6308867b03b609ea918c48109ba133a916c5970e89489e1718a34a3fb39641448fd8a33b1cc42c38744a2e340a4302510f82da06ca820c47508f21082814c59923f93f6e3a0874302de0d9278ec4f90e213b267bb8e2909963de2715ce2b1d92) (ReplayFast.packedGroup 6 0x29e411a83f121f1505e38b839d0ea950568988768a827227c55254118e262a92a07c3990eb1503627f8710a81716cca04c7150ea5501e39c8710a757062c9d554058626073220ec45708a6107499b540382c21cf4a00c13f27ff04240838710a7fb023407390d101664e7c06493fb890e1b349d052ff81ee0462263c66b0cea130225fd2ff0ca912ee263866f097d12ce25d84b30cfd1f3e07187cf09d54fe61808364a7ef0c1411f838e9067059409247d98fb220ca9fac2b1274120f6071885309d613249cf47df907a1f7a0f4c7db03d20a0c06453f38062037c3bd53f18f0a4fbe3d38116a7db4794053824303bd4fae19781268fef1e1c3fb82d4a7d3011c01a81b50c7e07ac3ed87d10ef619040e753e7885620d43cc534780ee4d1a9f2c2eb0442088c3a453e388ee11629f0c7070a654f7e335867509854e86350931ea3bb03e49d0463f806a18fc31c91dca7bb18e4216479b81121e6a9edc10521f94f6629593bca26b1a1489a53d788ca1e229ead0b122c24f4e342871707461d529e8c66f0cfa09e29e7c69f0ec94f361048035008a052c8c053cb8e5e1c429e4c5250e214f1e24584c2a78b042c38853c381ee045a9e0c1bd03b54efe1948122a77b43ec0924213842607ca9ddc52d02494ee608a800701454ede2ac813ea76b03fc09253b3a69a045a9d8c0f9022d4ebe04780b28f5b1f643d653ad882e10ea9d5c081018602949d4d1e50f394d4e08a935302714e9e20b8436a74b14ac09253a381f605d409c87b50f7d4e8604180a302ea1eec3c8539f811a039c06551a7a0fe42f48d3539d9046208484b907f234d4e6e3a793972733224440b88e5234d4e5e37b86ff272b44ac9c9d09906d94e4610d81daa26b44d43a9538f843a07629c6c2f127170d4c18b53898e2a16cc3ab5183807e460a5e0cbc1074a31629c3d2030c294e1637d836ca70703ec09b538181ae03547b0537f8112030a9bec0e301b2388a9bdc033006e00d47455379855e0fc29bbc6b7045a25629bac511022d21de07582a711a5191e3c388770c8d4dce34987150ea94dc61168294a18711cc861536f836a07329b6c26903b14dae1ca83a114fd4da615380eb05c945463899150a6cf00fc01c84c0a6cb1c94984536383421dbc9b0d0a10bf14c2e17f92b1871e4ac41c552f18d261d622fad2f10b822cc497885f5261616bc2e281a1168e2c9c58d83d325814c2e97885c10bbe2cc42e085c7035a0684985534182d204aa985cb0d26822bf2969c16d25a61672978c5f525e216f42df85d3168e2d142d7930aa6bf1fcc3ac530b87a62c9c3918afd26162c6a9aec4cb0a994bc69ae8b45166206b42cf85a10bea16bc0d0935f26c2179c1c98d4b15ae0f8c9958f7f11c20fc41bc877d0d9a4bc43ac53619a962b5c1f18f7f06ee1cc4388535f8b4617d40d081ad1eea2b5c1f18f7f07e208ec1c782ff07462b029aec5f5168d4d6e07680b6a6b3057c0a0535781d203329aac11526a71e9c3d953378d8a19fa8bec0e7016d31f635b912a8beb31f42e085c50b8e16842f185e10be9319e0c58e288beb2b5c1e581ad262a16bc2fa86cb07ce08ec8be8d3f0eba19fa2fad3150bea2cc25f6c7fd063117d663385f5161921ae1d682ff0ec219c41c745f58e5604d41e58b1b0ade455c43588650f8a22140cb85f5017e13745f64c6798ce3e3263ec5d718f94cd61e5933498fb2cc45a28ad7079606b498a85e10bc616847bf87730eea0f9c63e85c31f1a319c09a8ed3028205849164c7d835a4c546a585af0ba244bc99b4c6798fa13746335351841646029a7c56f0bed4c5e3469316a69b1e5c3d5534b85e60e541b7534987962b5a9a3c07105d54d1611d8390a68746049a15335826a1cac99a517d87ce45f29a1c8730afd4d0626e8f8ca67f1a7c1d78760a67b0f4c998533b8d221d6299cc105027d4cde98a8a8f1552458e1e79162a66b0d4c178834aa6670f3c11492e8a663239c46c876f0eda195c37787529897068484f4c4198961374620532f8d3e1d82228c6c50e6e1144318532d83961c6c30b532b87c62222994c3e523154c9e1ce88b6a64b1c543ab53238c6e185a990c23104f90aee11882baa63f08c433f531d83960c5a98dc72d263316443a053178852186a280c2ff0a0243e2858c3a321614c560d08b30a6270dfc388530fa61e3dfa988cf7f1e4e0dec7ba530f86f63c9a986c1e72325123e247867e8f03202c3814669817e120414c87810cd14c2e38a869126131d4c3f9876ca60f14041c753058e6e1c42979c7170d264bca981c08d00594c063498752a5ff1cbc31a52fd8d6a432297dc13525f3111c2a652f782ba04f297ad12312c14bce1d3875aa18f1ae486352f18d0219fa977c6370c654bb638b8756a5d708ac1cf91aca5d302fc35c8294a5cf05fc0c18efca5cb1e243cf52e3817e1ae491847b98f72151a970c1350e56455e27a9156a5bf19f413e52dd85ea0dba96dc16302814b664008702a5af085c0fc517d8d9608ec8be519f82f605e41c3919ea5ab01d421c52d380ea06c2968c4330a614b3e17f833484eb09d433f52cd82be04f295cc6b522ca137495c9230a5971e9c3c252c9875a1d92963c39704560dc2962c6cd0cfd4b0e27a8518a5831c8c2b792bf8eda42842fb52bd86f60fb285dc4f92282170c0bd90baa57708d41c452b98312))) (q (q (ReplayFast.packedGroup 6 0x11c7318e3d0ac218b431787410e861564a014561808e38f40248e6319ea39b40fb8027038215842b1813ea76f058c9db4e6d8092398c03d8077290239b42ac8457005204faa40c0471c7a085c10c9240906303f40914569906221ca2b0c5610ad21c422b1c07900ee158aa3fc21703ed51f607e815d027d51e6316862f0e8151a607790d087130c1411f8388a4fb18d493e863097d3139c2728be8a17745042e190baa8ab1a8413f50bb802e0bfc38790bb086614dca26c16921dd506607784c0a34b1a6407684c2a14703c48874aa98852428a553c72522552a9610e81de8a031ad48d2431da8d22ab4a0c8aa9063a2a8455282ff289a2a9c39086af11f623e43988a97079a44ac470877d0a022a941d69455155551363989478954b2a54a348aad063a2a84a0c8aa9110a2a94a3e8a79039651fc55586970ec20e4c46e8aa723325134471547f8d1e072c398888521360e9c46b88d5119e481c3fe907f0c2e466431b8aa70d7646ac3188a9d0aa61ad43a486ed06a21bec18b547da8322aa434d947d11ba2a9aa3ed33f155651a4556919911c21df4a3d48dd8d762372991c1c5264551ee1d1889ea8f3183435d86490aba18c2280c3f10a011cde3068737153551d629a84b70a6551a618e9468a8971a5c54fc3ad0ec12a6e27b8710863b0c7452e46eda51e1da2375c6ed0cd61baa18eca9b063a175c2ea8aad0d6a2a7218eca9b063a2aac2eb8aad0e461da454f868b15492a7e470877d110a512a462c60911892a6e29d94750bce2ab454f8aab1536233c83f9478953f14eca3a85e70922506455486bf155a2a8c47c88fb0d2e46fc54f83d3034206b47bf8d4b2582467c33f85af035d2a6e248941915521afc5518885242e2a6c34c81ad03424a746a58f5714f151e69958a96a8eb178c54e941915521af4551853b152e51d40a181410052009c03c807702be114c0f981a1079651e43b98635154e3e1e2238f86a8f347047bb8447154d51d654b813528e951de0d68ed2a8eb517c55154738e1e167c2d481af072151c643f913ca8df1df49e9546da53a44cc89e478d85e21cac3c653e984164fa2a35c1a11f1551a62f08aa0a833506455694690bc62a8c54e84e514ba2a8c0d681a11f1951a6a0c94678bae2ab2a32c1610281518e0e99422a8b31df43aa541d8b5241eaa0cd41915460c7455586850d522214a0e876911c21df4a25c75511c20e8ca2c8a94a8335074354876911c21df4a0c8aab11ce1dfc472887f0fca512ca318a9b09ce1a1c36c82cf14f21a7c3b285af28a217e2a31c6a90ed223943f2887f11c21df4a0c8aab2896429aa30c5c70ec9512e1c983af075a29e454a82cf0d121b6427284e7153a2a6c34e84872896097405085c70985173e2e787649e9f18347a7545f835a0684769545d8c721a9c89e545b84360b92a2cc2ff0efa51543b38885253a29e4a2bc23507e20e22a2ac88507564a7453c5453863a2aaaa28c1a114b9513e895866306d951363fe938d152d095e1678256a27b1a2489e544b83962a92a22c69724ad4b662e08762863b170418e5117a71a0bc496c50a38c2a12a47dac84311291e3e21f847b21450c7688b8a9f250a2a6c442875f0ec619ac340869f0d2e0e4c53c8aa5155210a418e83ad15322a5c91182f50782205c40a9207100e185431b8639154e1cbc31987410e8607842c4835115421cac1a4431d953e2a6c55284290c0e29e44428a950396186c4468897240e20047da831d0b122a8427a85d7155a1c8c3a694450f1d511e10f81de863b1d0418e8fb788f610fa7dac8850e3e1cb43988aad15422a5c3a684f505e21e3218ec7410e8a0d44112831d03be3edc2888fb4a22f4a142e5859122221d8c340869f072629e45529117152a072ca2385310a721c1c27e9449a4c21d12a23caa5110a108ca21861b0a66225c0888801063651161788a96a22f2a943b18885075a50fc54b8a990846510c9118533102e0cb490391170e912216377888515462a9438987190e362aac54f8a950b22172c94291110ec62a5c336869f0d2e0eb453c8aa91532488c1e091b711d250fca218533064e1c44396912d1559510e38384fb0e82510623d8438a87f14c429c8707065a1d12a1ec6a9078e4e6aa1dc4472442239442584cca86b108c2544885910a50d2a1cc4e71f192216442869d0d3e1a5c54d8a791552139c1739411859e3fca442ca5d28222ab43af8a972872178454e85af0dde2a8409a85c523e62a7c54d856f22ae137443288850be550e6a0885e3155950ce9068408a85b0b3c2045411a8222aaca1986ef154a50e455484e722f61aa438d8a950e322a7c34688e511c221fc84b86d90b8a50b434f82cf14f150e6552871b152a504455586970ec250ec1d8943914f150eea088aab0dde1d841d68a99078e1db2a1cc8e1212e504455586f50ec20e4c1d68a99078e50de115836ca86750cca1ad411155550ce8f98a9aa85b1d94a1683ad07622a64a18c22b14f150be31b82c10dad50b637a876507260eb454c83c706d94a9638793f7254a0e3aa15c495087150a61f1909ea84f04d476954258e120ccaa11c2ff28453bce2238ef2a84742bc19981670249222e44588b2a84341fc8955419a8322a645528399113d5066a0c93d31529507e31c8614a8335064a09541d8e4a2a5aa0dc7070e8d50661c98767074a) (ReplayFast.packedGroup 6 0x15a421555ad853e03ac46952c38b6e4b0a254c481095156ae16686d6ab531c1c3a255a782ca06a2aaec69722210af6a8980fb2ab90ad615e867705690a563568294ab4b23a43b755a391c2425c96e55a18b5a13fc2f347c5a8521f1447490c8ab0f561c25e559fa3821952acec60f0875564eac98194ab371a0ca0f50a1a14217eaaccc0e924a1565e08493390b59565699594292b271f0c473559182ca04949da81030b59563e01280290a0a05f42d6558d81da562e04790d0ab132c542db8af6918708b446155878d42434425d55858d7618c2ac1d07f24413e860e58fa0a787051c9e155818aca04fa9e2d1e52a89043608693c4aaff128cabec08101a60292abdc07700e606a2abcc03708ce4602abbc14902fe4e8a3c9c0db01061e4c052557588ea01f2ab9c0892a2d55c6041803101c605240bf80450ef61eec0ba556f8e7a43eaab6c4d7273d55ae8c088730b0155a63978630aacf17fc0d65565a3021f340d355638c0206b2ab0c18b02e947d604180df23ea5522aadc60303550a0623e955a84ef09dc3388280aabf1cec388555da15604daaadc16d2a154fbe2bf93ef10dd55662d18532aaaf008486845698ad215f2aaac4b70165554e07680b2aaa314ec0a0554f81da4342aa6c41708e610daaa5c4790b39552606f84a10149551e25180a4aa8b020c05251eb829205fc8f58138aa8705b4aa0c0e9036154fe26484eaaa7b11d4229553b81ee53caa9cc08d01ce02caa9bc21f21c554d68f2882b2a6925b607e813e92d725b44b5807caa6b129c2158009014954ce07f93a4a7af01249eb55318026006c03e552f837a0c22a96c011003201f2190c3210e2154ae25380a4aa5301c4039831f06c9549e42988510f52479408a9525800e0292a91c32103b5548609383230e214276104803502aa038c84e551f829e4ec2a8ec32d21d5024604880930cfd546e0b185570b39546623d843aaa2f132c061551583160a24060551383164dfa9f8c03327e15446019815308da4fc29ddc0ff2775029e04084a1014d18fe34d863eaa1f172c3b1550d81ce4342a85c03901da01f245bc395078622daa84c3c70456469aa83c725079a0d4c8e8912aaa0b0ec49e75503883610f214fc29f055619faa80c5410271097607c83130229095612a865f04b953fe2ff81aaa3f300ac0ed455f822e47e42be41098abe042409f54fd89aa491a9d2c169274953ee26b8452a18301d486054f98bce12442d641d183fe06d40e854f789ae4942a7ac4f70b0e14d2a79c1a721fe045aa78c47309ae4a1aa77c089018153b653b8a6307ba2972006c69f001a1d82a75c27904fe03bc05954e988063402a73ca3916595206a649480a9cb035467754d18a565362605c621181535760a380f7026d3556a688d5d1aa9538e18a936ea9c3039c04680c8a9bf00f401c827ea9bb036ca6dc08301454e463089390a387470c21c54d982ba03f409254d782ca06ca601c341180553560b294d381da06caa68c20b040a3532a67c1b50fa5532ea658784a99b036c0718cd0a7731e243c287950f4e4ee2a65c7a70235532600c80610165531e197948ca98b011c0218ce4a93711d4a4d54c3810233c2a60c0f92055003634f9257001952fe0b2812aa97b04e48ff857ca97703fc09454b981a64602418c15d10611e4e3c981a6a91b1844a4654b7804202ca691cd291a460c4c67c54b58092011468a54b38166008409154ad834229caa49c4071ac5522673694931a8d39b673685f10bde3672736cd930bda36426c1c21f03b5360610f827a926f36142898d9e8c7f0b8c374400da946360c1d783b10e0a184434f82431b02522403a807300d2034473694af03b61d0473194a526f6352c0d18d571b4a3614306846b0c26082c59c8b37126e017431f88351b320034a5654a58c1e14a421d54898d3e0ec41d78d8329463604a4494a5295e11f4a5354af8c1a49a48c7948aa94b522438286110e82398c6a581a50346529403d845d24ea11e40ed937b1b4a363c6c28d991aae0124209820b0c261e1459c882b295b139c21654a58e0a1d04a52949b1b1d529638287431fb6183410b82211b4a357c6cc8d670c421b4c59f549b8c1a183c2a98456a913526ca444d81a94a18dca5682db295e52cc54b83c11b0152ce1e18d8187d23602a58c351081152be3068a9915622ba456391b58e520f244b081e7236952b633986e8a94b1c143398743294a3f6aa55c8ff120601f2a54c8f911f601f2a53cd9f1b3217c46a554a585c2089437254a38d3e1d7aa50c3411a1d527e33c870b293b16b4a41c03b2905526e034806b036552660b3812aa92b1834a4a8b1aa92f017441a8430a92b2c6431c8b16a92735142f58d42a9232ba431c8ae6a90b183403380650ca9360ea428d8294732cbc31c8b30946f183451b8a330c7228e2a42d48529220f1c6c054898e0a52248878744a9231d9c1d783eca91f194437152758e0a49d23edc7db0ef5523610e81daa917352c6b884071acd522673690cea90f0b6c3725485875e2b926c1c69f166a1d7c3828b2d0c1a2cbc30791f30bc2178c2e28af70f1e2c8422d8b07162a10a42238d82a90703fca40c08f2275500e306923d80f201dc32a4e6d80e603c4076923c9cc714ac9a0478b82e216b2317c3c1244648342064561808a158470745638f1615f22b0ccf50092)) (q (ReplayFast.packedGroup 6 0x8e433f54eb8d3253aab47c41f08a55a3672b8eff030a3df2b45c48709814d5607b814726a95a261d792baad0f0e5c54456858d8618c298fc69f001a4c7ab0bc2cd2c2d5a0e23c843ead0321fc443567f859a1ab436c567d83420f2c205567b8b7e4f1ab3cc5b71601483e0f0920e9003200446d56778d820fc2b3ac3a3158959cea8684daa18b1ea4429465b87321d2c1e082f50e56196c8628754acaf0bd438a9656ace3175c5a3566f846a0ef2b36d5b70e2158d638a874b09ea58d2b35c6650dfe0db2b2bc4f52cad59a61e58adaaccf0e441c682ff077910b6309842ca32f08ec1c8838d060a0c1cb048675092e12548cb804f005959962379564a6bb04d4395935d0331598e2378788acc33df41bd8f72acbf10a42544297808e010c14b565d87e24aa2b2dd1a3253959662408890a20f441c1af56578e5641d2b2ac04f00a218d2b29c67d04f5590e16686ad2c864dc40c0840caca30f3c97451e7a3ce13aaa16d29d22c250b23edc34b069a0bdc02387db03d5593e07c8114a6ab4d5409b50ffa1fe069ab26c033006e147aa16c3a52859592e31b8746ac6b1824b1a564980e252da007c7dd001d48a6014802b245108e611e82390059591e26f84a8ac8b125c24a95b7005a074c1995643878608b41b852dd87824b72b20c6090d622242b1fd1eb081558e63559638ac7b1b34248867eac770084092563989be1b52b1bc5d3165558d639388bea5df1fbc43f82930dae07849775433845a0b34a19836c84670c0411946338d861ccc319443788f210daaf8c789107908ce11995f0ac6719bc33e827eac630b3c206562f807a00e413b449b89361b62b16c397152158ae012802902f953ae24384c296ab2dfc1cb8b54a1cf1a648735143a9d6074c8a1919eac531a54448562784420b92b12d5f3275d588e0b393b4ac4308d417f83ab071d4aa61d592a8a2e71aac8b94e9f8a2a3a7a9a2c3e72689587e2e095049ff702440594fdd9ff63f742028f66a9d753ac047827eac3b03bc05b561b8cd619d425e561988f210eab0bc6ad0dad3bd639786329c9f393c7b981851de9106620c8436ac2b017442b84eaac2701d403c81a89f430e847d05611a0ee0adc15f821b2c05583e839960d81e206a204ec09d011e130ab05c27d2a720aeab04c70f06fe16b28cbc2b7232e0afab03cb5f07922dc212cc68904b1581625d84c3007e1232b01c0eb05d958068d98626abff023c05a55fda27a229c458538f85fe57f407f90af271e0cd2afec2ff2846076403b821d024a0cd2afdc69b0dd1202611682f503ce0d2414987ef1011306660c83c7078230ba60ccc51079a3062a17c6c7056e50bc31947ed8d660b343f64097a4be033c04b838eabf30604728415da8ca05040ae8334abef1c9483f90bd2256198c8d0486989161a648cf46fb913e233c85e907f0e261a2c43483710df6198c89555f58d161c4c30b55718d5a55c2af9c48b225d07c611d82ff03e257c60e981c2a35b1d548d191ac92c31a6c11a82788fdb079c3f68960abdf1aa41d082cf2a0d57b61d082c50452490aaf5c399045a227c8d191a0abd31cb43bb55e787321d5446790bd078e1c948d08663251d576646786632bb148e691c8810abcb08c434d867eabbf11dc229518d859a4632ac9c755286f1fcc995515f8d3612448af54178d6e02fcac9912aa51f4a3c8955327a82e468c99349618c7225821cdc2f3073650da334c6b90cd104ce02281328c47182431152af8d0a4abaad5c6852bbd15a62348568aa770524a9d53ef82a64fbaa90c1672a414f2e30693caa9e7053ca7954438a4a510a95ac5b325693eb60288fac9e5b012c796481b8e4a206a961c715258555c634295aa857b062c15e5509872e54228f5c0fb23d554d607d9570aa2b036ca9a543b811254529d5c0d327554bde07e92f6a83b1ad4a1d53978b3e5072330c661272d2a9e3548aa684bb054412e557381b255caa8bc0d92a2d54060a69500814f0364053558f892a563aa71c1ff29c5520601c9480a80b053c08b53ad84125012941c47b2759182e3979282882b182c20a5523843a548a9ddc16927754dbe0ff936ea7d7059c9f548c58d6223129b6c21b26d94e0606c9380a6fb03949be48b5828e22d2452c03b1149223e110888e95330c7454c55cf81ce573aa86c08d2a19578e0b293b48ac3010c2b054a588e64eb2943c4792949173e34e85cea23311cc943510983724422315c4730c5541de01e907690370f6440d9118abbb0e5416695dcabc30e8c166922f27a54abe9578aa6ab6f0c0cadb55dfa51e2a9aad2d1b72b49157e0a9855eabbb0f0ca1988b6abb70b6c99055d9a17a0db2aebc3b10ec157562e39504aba7195c32f9394a39f08848e755d1917a20141a455af82ce4ef28ffc5eb2b5d1f6623586130166434424c824308621f648ff55cf811a4e7c36680c8ab9b01140a68788ab9701ec03a82e50d820bb28ffc2050c2606d40e742b1847a0ac404c457f8afe47fc09c55c98d9a136a9bac0f902a64dd2ae3c1590f11001601b882f0f12001421555c581de562a844d08909d5570e8f2957c90f71e5c43d55c1803e10eaadfc2ad0cfd56f60c094eeab7719ac33b8278ab73027404d867e815702ac01655b7860200b2adac02b03b1084e0dc8212ab671afc24386990cfd56c60bc802cab5f119c287849f0ad3) (q (ReplayFast.packedGroup 6 0x392c77781851ed5533e02394ceaed71a2c2da84dd2ed55ece0bf840a915b0e7c45691a3113d59f61cb9223241a59f28a1d1432c415ec694e916123115c9e34690e10b625c9aaedc69b2bb55b5e3a796d6af2317dc0ca85af2f215ebe24585bf09795eaebd590e0a287450c95457ad9fde184c7d4528988525b1494492c2af57480cb6257a9919e41fcbcf57a78b622bfabd2c76d2f470f4c1e68a60a8e351c447257a187a21dbabcfc3cd11115e6635b9798af3b1fcc3b7579b8d16502ab93cfb52e4d5e661ee876eaf2f17fc2d642478cce091abcac47f0b590dc611583df06e1462e1e8918aa70b1dbc3b6866327095e4e4729328a7331d3435a848127315806b00854c8df70f1c37d51378d0616dc21491372d895e460b890a8af1f1aa43b747b989ea15bc3dc578d84560e7c8d657678c722312856c4e52816234485647b98e9e0bd409a872b0f7147eebb391faa26f44dcb23578b8b6e4384901875aaf1318e4b9051638342458abc3c7252d4d5e1636090e6af071a14a055143870e450abc0c6e10cfd5dfe02480470c4d5df634c916eaef716fc85452b3a5664e22bbcc8690ba15dde46b887f2ae15dd62c88744aee7223483f9734848f091c257485f89ba120442f52bf83420f4c95f577188ea115a859c1a1216545ce1669172aedf02540be576d8e621d1abb5c7130ea623442fc5769a69a4f0abb3d1332cfd5d96389929caec70b3c8b9520b89ba482abb0c72322f55d7e27286850be623443a9575d85e21c7445e575b859a1032bacc77d0eb15d5e1a995e0853708540df829b03e55d561e98aeea99f07fca6740c181020302ba9c26d2b895d460a0813d0e624ffaba7c479007e012c07591ceae9b3fd474985131fdd3e0e7c18f8f0a263a1aba5c3af279d5d260b290eeae8f0ffc80357458f5604629b3c48b26cd5d0e010974180e2048a962c23b25895b76360823105b65b72b7ac6c104620b6cb7a827cae7f21fc40b56ddadba0ae2b9ec6990dd15cee29c84fb08715ce607b93f0ae6f2fdcaf58c94acb7596c911442d88d610b2b16c3992c5950ee06b943aa177007c85d57358e465aaa98bc719262d189e3908626ad8b1c54b62568b8d325a2a870c71921c1548e0de9522ae67053c9f857318d1a5c9ab72c2f52dca46a2a18c22d28615a163999684a2ff130c25d93df091254648bf56ed8d265bb2b97cab30b6e2b0ab96cb290b6e2bd2b95c6372e455a8615096a086eb0f5c1ba572788525c9ab94c8d710825c9a751c50f1d455c9e26e84a8ae4b21fcb91c6ab09ca1b52b90c6a70da922a6303822d0d721a34971848111511fc68dc87f0a74702249d1571f8d360b6c374535381ee4d4ab8ec22d06d945ce3439172ae370e645a45719a4061d4ab8bc39515855c5620b8438ae271ea49e154878d361b04a4353a383164e8ab88c6bf09b55c3e27286d8ae1b139c34386d8ae171aa436a50e98c1a1b1c87457098d221a2c57c448f8d7e123aa5ec14d29790d3e0238045069d5c062988533086a5c026c1c1b91b0559663489658ae0f05c48a04c5f89ca139c62f57058b622bf2b81c4790a6d5c06090807cac1708c4b0556ff884614daaebc69f2bad5bf67e39294adf708c436082db056d2fce35b8bf2ad4f0bd41ec96a6adf308c415c56f78cde19d437256f5aa720ae2135c25f04d619fa5f9c6b517e5230e35b88c2ade708d417256f1aba64a3a8cfc5ab233d5bae11696eaaddf1b3498f53058c1a4c12083c10702855baeb75836caddb0e7c97596eba3461d6aad5c6a92b554d9e34c9366add31a143a9542385fe0ce407f942297db2fb446a530589fe4c12b73c22b10355b960f38815100e0d22b71c02702f94a4e24086d525261332b70d3ff02855806b008866adbf47ec3f99220adbb54e413d56dba73e130ab6cc6a9255d5b5e11688a6ac531244af24a9f875a43e43388a9eaaa71d3c11584812c514cb604795528637072c996889306354e561ee86b7045a4e52b6ad5b902f9229e35c8481114d5b4e33b827cada31a6c13d56cf8d6a1da2313c6af0c4d256e1cf822b0d26256ab66c3dd18f95b2e3418890ad9303a406556c7a2be08d436082db12c209f49cf910505715b162db91faad835b0457256c3878e204ab60c3991665024e05a95ff012616b2b5fd61d0dd11cd639a8710ad7b178459a56bb87a64c22b5cd5090fc15ade57b842916595ad634b875ead3f1a54b4f56b3864a1c42b58cabb07422a22b57d07f0fc15ab601e803b06715a7e35a848127355a1e34995e6a6675a1c5724edf87a231f23bccf5f1dbe061471f42fdad5a2a2217dc2c52665073617e82fb0ef21f440e64c139f6e1b8a603cc13180e0e8c62c4ea99d5241b4289904e97835a7c5e05699ad322ccab56c3a516655aae35a912aad53426496e46618e9a1982b53d5d32bcd5a563a790972d2908e68ca82390b5959ceb3994eaa89f1aa4342928e8e071b048744665902a1992330c6610e0622fc8db866591c6513a330c6650cc1304e1cc839518252ef65de8c1307422f4a5dec3a3074a2ef28b7c6c122dd5a9681190170a263a72b51c693074a4a3aaf2c6c12bc940367c8900d080e3fdab50c21505c95a7e1cc839717a55a760bd817922755a6e36590e8ad330e8c55d566facde0e42b4bc3810cfd5a56b3588bcad270f141b65691878a0dc211cc5050a0e) (ReplayFast.packedGroup 6 0x5b4c498438a387051cb9c463d88c6571a276c441017219cc33c84db09da18f46c28d470882183c58492d50c6e11ec8e194a1ae322c3a96ac60d16162c24339866d1a92612c31c8b0d29421b9a31ec4ed1b0a18f46d186790e16183c96a84b708725e5c8b4463d9b0a559c33c866d0c1e130c21a988f0871147e27a851e89db11042308d85311a18f427656f18e16183c21e843908f214ca31ec5af0cf2110433980b909b63614336860d0c1e2c24585863d098610e4578847b0946335caacc6390dc62c3231ec5af0cf21c2c2d68679088219cc05c84db123a3614a41863d3066492231ecd852ab26032276c6790ce602e426d80d9008618343078d21313662446878b0916162474a4196f119f603d40a3989d08f2603421c850909324f0c9f887ab03fa18f441d8d4909da1b4432a589d99f616bc38585331a8a1444581589b8b5e036433c866d0c1e130c65f84390102128c05284790f32351442b85eb09d562362d7988cb13303b4ad3589781da05b40d4484f8d161c4c8a7479b81b202e4306862b218613242758565109e61943cd57019b4a602c6cc4435807e1c2c307807900ee018c038816d2b3a10d421c50aba15622d221ad7010869625607695a7306510d638584350a660594a988122ae331c4c3459718a5ab183c04784b725aa5552c48c04d020a5bc2aacc70b0c1e624421c95590cf219b4943860102da624ea6984c2b1231c2c03a807908f253fc29958338e16183c23d98332a31623e03a81a8a7534ea4051588d8e1619e43c5588b8a8247aac44d2692ee94c0e0259302b10f17bc57b563bac764342c21c52b308561860259860ade3184430780392de1373610a82a31b9949c61539270b10b05ac9335883894602a2c40c081014561ce07c9872b0ff0c5408a587d82d658329b4c221054e0d949b483e924e25882c3dc557028161e607181a6b0ef1c34c048335272161d604680b0b0e7053c08a5871a14a4532bffc7052ffe1d0ac37c18519bd6196c32986d82fe060466e42bf8096013c15f586b87960f045c0586987822b6ac00c7050c1a60043a154a18c1a184410a81f69a77528469d565b8e26596a972d2e529dd619e07495a6b0cb343c0c58ce0b0c75fe459a586180761844307809501fe00b2c2fc37b076d617638b8754b0b705b43019102b0b318343089857843207dab3ad67516915286a508d3690131ca435983d5101161562c89248b0a701e403d8364b0a36034924584f80e6433ac25d84b1a816136264862ab09734dc3108d48b08b61146d2548d86565232bf1c1672fc56126306861128fd611e58f8b490b662cd2ab5c5412ad533366668cd30a2632e2c22cd5f0c42363ac21c32d293161066d28d850c26355ac1fc12b24c21724a5b583d9a165304699583b97ca0f2c5af5839844a1c143069269240235d26a7cd51198212846a758378cf219b430791c3098610e2c1ac5c9016d60cea3a84389aeb19cc33686e89a5333246ba84a11aed24de49b8d0a9a4f349c69484071a4160c66868cdf030a3482c17cd351a760c3c69e582d9af6100c6b8582b842a3732c14c06d00d20b92c13c4230a6960966c585ef1b0d1566306860f0ab2115ac11c691304316d43ac581f8a5a6032917d22f113d60760e58b3caa6f087ca9b981b88fa12fab8cd7190c29323635386ab19196066179839d062d605e6ab8d67049a3362c0acd991a9617bc6d158138c1a604603a80730ca9603e38986a728d9603623c959cb0171b4c6b358098c22099cc03c21b03b1601607481a8b007001ca0258018e8a11f48c757ff8e0a183410c97fd8e8a5fee23e8654aff3068453b57f78b86122c34c84bcafeb19c433b86e4afe703c4b134627a332448c31357f19ea237141268f62afdf3e4483685f120d15fb67f98fb9049a3792b37d66f07155fae1d394aaafd317bc2f69066afcf0b1416789ae97db2fb43ad57e58b0e1d02bf1c32d06c92126460884911895f86328865300f95f7e4628ae8afbb1afc028804b090e136aa0ec48128395c9634591990c725c9447257db8bc21672becc697237d3e2e36187332ca93e160c28f8509963e2abebc6492ad154de01e953690f71444052887b0b714ede23a93b70ab200a422951af845246babeac725079a4872be9c3b704fd518e89d87110a0a13e4a31802c91a70a7c469541787ca505aabac0b3016e1a6c048512580a255d2890d12522415cc62d89730a02b058499c4e9ba02a3a6c2899020afa30f1c1cd57bb83425eeabe0c6b32f815f3e1ee97cd8d6e2562be5c72322555b9637a8754a23f1c9c88f566d8cf2125cb36466189ea1c8c33056cb8d265e32afec7292dc945162008292a0eb181cb654a258d1257f237fc6070d16451444f4373944a0dca37ec6fd0de21bdc37f9074af931c4caf35393878e25664ac97c90dea4e4abe4d12b0dde2562be3c3d9154d5f163428754af870f1c9c257c187aa46a40f3921905255ec610f81d8a8430c1411f8390a3131adc8c497b110421bbca104e4d9c9a3db40c28ef0af7f3bdc0c28e50a23f1ac488f57bd8e461bb2bddc3cb216157861e495e0ade3023c01651518d1645428a1c3ab228557661e395d32de257643aa571bae362bbabdcc03d00760cdabdbc3332b5e0ce28a1c2ff2d5a450abdac393214d468e8d1971ca0273a6428a9012a1af08d41d590d69c97))))) (q (q (q (ReplayFast.packedGroup 6 0x132c68249bd886a06046c280ab303e1834678937f309a3412436c61126da3614055981f0fae33f468380412ea633ec94396f1093211e421a803f0e161c34025808d1b9a5d3c89d8cff1a02043c02381ff02aa156468284612be11f5e02097531b0a02acc0f803f0e161c343eb804b011a44ec087882d82c661ea3ebc0412ea603bc308936d1b0a02acc06850908f210d401f87d7239e21b441689bd1a1a18449b68d850156607c077803f08f2473c02097531a4634b438683370ce619e430681630ab201f426d8223042a34946958d310996302a4dec0f9030253ca416c435029e3614055980d0a1211e46738cdf19de338c66e82090ab233ac0248461105921b66c280ab301a142421a812d10d91f5e21a814f1b0a02acc068509009a01444e287d710db03dca79986d30dd1f5e6c280ab250e607cb788499086a345466e8d0d08c221b2020c0ef0c224db46c280ab08f2607c21a803f0ce619e4386833919ae33d4ba791cf25aa0134027805109b601044e287d71a2a33746888d1309960c544de47d7886a36140559287303e5bc424c980d0a1203dc9e194f30f561ebc0c287d7103e33cc6718ce519d2538c1d285ba938b10d496a8d85015660342848cef1a320614a9d40418cf219cc02884db009e0104026843525aa053c6c280ab303e1c3419c92870c1a609468e8d511aee33bc68c8315030a4d4c4e28447137934766c280ab301a142494384350bde11846a98d1d1ab607fc8e14d0388c2460267bc1a5086933d6c16843499af3614055981f01de11e421a803f1a06335c02691cf29d1335e21a8d850156607c6818cf729d210d40a48d850156607c68392871a1217bc07796f1093211e401f974f239e336c02881851a0a11846c640ab9b0a02ac307924908f610e42e19518999303ac938496da78a1e12439d8491ab120b607c93f0815702ac21a819b0cf219b42618cf5105a367466984a30c0a621a416c43519ea3614307866d015619e4261843908e611ec22e807b087a1424b788e6d02ae25b42be886f10e64794416883b19ae20ec0718d27199200c42518d8b00924604108820b1ade531c6a94cc98c22333c0248cc92acd349e3068afb15f218e42784cd7886a038c6c2860f0cda19e4261843908f6117421e85090c1a368466b94e515f62be405485bb301e13c24b6c43519ea3614307866d015619e4261843908e611ec22e807b00f25bc4382896d0e8e183430894c703ee35524b6c53b12da1844693803129423326a6381db0662331c2018cc892db25b4a5a4d2782ae038c33c870b0f0a47942d698611a4e362c667957f19d5349e29d8541267232ec68e957f19b933d66c2860f0cda02ac33c84c3087211cc23d845d087a1424b7884351cda36446688d951b0e055c01880db0092349c67a85629a4f08441058d6d298e354267ac53b0a8251f468c40ab886a1c2c38686110156038c07092d51b2636446b1808d26da02c46a88d7719ea14cc68383390a220c5455b40ab81564922504cb131632111c58148c78baa2c32436c1811a8d02ae6c287050c1e5464c1980ab02ce48b218dc71b063502ae6c2860d015618ac2ef90c2907b11b427591d50af902ae21a8a090c1e361423d84390932546428480ab1b0e20f411282231ad6101c6b040ab9412183c6c2847b08721264a8c8509306610d4736819b0e0a1c2c055886d107a34b4c4894830ad634642a08605144d21b60cd8065044a088ca418d268157282421a8d85306639b4055483d8c1a21b432a40ab82e210d43078d8508f610e424c95190a1200fc3068611107a231c32a86d12b8e013407e80ab2305231e1128223292635b241ec4350c1e361423d843909325464284883d10db1b44463483d88c601240ab860d0caa07f410f858310da21cc43891ed230220f4678803519c528263078d8508f610e4c1984351cda066c33c870b14125272678c1812ae528266c8804b00a25214bee8cf11b12132c3028a08ab8f231c6968d8731163462ab3d4a119ae334c66a8cc102ae17b410585629a37055c0a48d1aaab315042b14d598092011c6ac54e59b2a128c66b54a1806a00c466052d581c653926c6ccdb1a0a341c6a3c4cb0f9d33ee019803519f933d633c870b30c216b2276cd3f1a6a373469b81b501ea02340738cfb0e161c34687810f068a5d4c0f48d3d0f4a61fa21ac4ed1a9606b46c285ff19ea10d4c024a9db0163692276cd850c1e13b454e8d472a3261426a3cd850cf219b43078d4702ca14bc6c68439098603b40d98d8d1a8e14bcc0f92d50e0a1834c449854a5ab19b433c860f0872130c33998950dc5363623d87051e51351e3858d472ace14ca6a3c601250e19e4336860f08f24b5254ec60d099218ac6a084cb1a8513b66c284ed153a3504307847308721264a52860d218601443858d43293615946a28d0f08da363425b94751a8e520c2f5879b1a41363624c85090cf219b465f84c32afa14bc3ca971319f52a766c2860d2b8e02e4339867909b62c2433c86730172136c3078d851b1a11ec21c9519153a52842e18434a943361423d860d0caa247430784390c6e19e48c1950b234a60dc2d794a0953b02e4339867b044608646b08d5905720a2454e4d8d817219cc33c973909b63634339866d0c1a5562b9cc60d2b8f18ac86185d9035913b62768d98aab32c2caac8b08a5ab) (ReplayFast.packedGroup 6 0x27cc60f83972dce198435486b50d5e28bc5298a112356292a494cc0311ea272c08996ad120e0f341c989bf12922aa448696e705ea1abc330893d260a24a2677c3cd059e47448ad4cdda44646dc47488889397241c677929c8a1b1c941cc96a68227272c47a89cb126a01ac036836519ba33fc47288e311c2481c43f87fd100e241c035806900da01bca558c030e4a1a0c35489bf0e32181c3a68283007200f401f82f106a65f54bae8d050a1a044c7d586151baa4fa418a80dd2a0d3416341803b007a00fc7448e950632184c1c98cfb058258ba67fcc0319fb456c4834cfb8d521b5a67cc48b0989272e49a89cb0742072c4df87190c0e01ac0368365120e26fc601874d007600f401f872506a6445c744850d1f55272e121893500d201b467c89cb19f60bb44e482cf19fa33fa680c06b00d201b403794aa99fb26fc01f84291fdd33ee67c89cb0d2e24d44df8c0300da26d41e68cfb13864534472920719fa18dc8708cff99ca26e267ec6c10dc533ee39786491fb533e649a89bf0e32300c94e88cf20fe5e7c4da4cf78d021a5c34e89fb0486300c0348039007e01b41768a430d520b3c36c8cf59fde12846e94ce7a5e6480c84849bf937e24d266bc045238533163978a1f8c921d024dfccf5137e335c01d803f255a16bc66249c58e26485a4dfc9d519ee275467a88e311c21ff484b89c5130626fc67c89e8938b2714bb28a1e938b488c67381cb05e21c6c1d0938a937f27144de8a1f28f626fa67ccc03007200f491189830462451c50e86a90d065f2450f87d90d3e0ec41c9827b137e0b04a834cf7af3e300a67accef120d33ce4c78811131533bebd48c0299cf26fc4f48ce71f2d339634e8039007e3392674c3ad1219339e4df83ad13d1339624585c70989335e66b894899c713e42de85ac99c316f466fc03b007e331209dc045027533768a3894299b700e401f8deb20a212848354cb789f214d2601cc03196e254266bc03b007e13e42e2853699ab1a2c3428a42996f32dc4774ccf8d0a1d62666c3c52c5a3db2665cf49062a3d92663c03b007e5ee43878536998b13e429b4cc3a63e0eca660c3992e2d32f6383853699771c3c29a4cb987964f5265bc5d7196d319e78d8c671d8d32de0358069036200fc01d94f5125e241c0d0801300d604fca138928983706844974c0392a2300c4904c0b8d0a42b2601c06b00de175cbed85d7125e23bc0d0806b00d206ac01d803f1f052f9e18f8760970b1a8413d4aa9875a3e5a54ec447222527161d787d8937b0eac7cb486d8102034c9d480c0903f10a484847d984621a7ca6f47d7aafa132c8f347d188e65c523d1c031008652e23c1d3ad0f5a09722b4c3d3078a2f9a2acc0d92af113b6293871088ef098c95144358fe65e6a1b4c725158d07a60d092b4823b175456f40578d1a2aa202acd1f0ab201540688041084619e4385866d097a4ebc2d6405580ae0154068804108461c2c08e853502da556a08ec0550ab2034433c870b023a4d6c9d7800d2f2e174208ec041084619b4bd781ad00a9015e02a98990ab101562ac80ab01a2010421187050cf21c2c33d870d0cda184402a8d211a8603640728ce11a72012c0468dcd0ad254e4a86936d30ea34dc08784bd048634d469e838f023a398c6a280570442526487a85090fb2352421a84771a7e35042b58369068a150460d4057b05e34ec55740558156350c2ac80ab00aa015c068861101b203946708d390ad261849b6927109d904760558d351b9a34dc0da80d10e1a0c2c199811d26de1f440f493691a7d15a601c86110c1e4c0a2acc55901be36622acccbb0ab2333c3c180ab197e034402084230cf21c2c336949b0bfe334c2628cd50a62334424f850f01b232dca7b8b850ad232f23c1c559199e02ac65f860d0c1e45a422a84d7103d15a6068818d0316332c65b84d719a2033407282a7198915662ac8041082632ec0558cbf00aa108c3eb8cb719a203946628dcd19861e8c3c185e90bfe180466a8ccd19a6127c2a085688f4732e465d804108461c2c386816b02da61dc6638ccd0a6a330419b831318051e0e0558783197d156665d80ab197e15642a08cd30c021e8a40fccb70faf036466847a3815632fc0b2878381a206c22acc041082633440558cbf02ca015406880410ab233548ff878319a515660b294fe815753342ac80e301a24b54c3a808d1aee02ac1fc8d7e886b023405541e980ae03441a281e881570a9c06440419b0a02ac9438da3008210d43cdc5ef1b3116e68f287a730060292020cd991b0a02acc06866d0b2219cc02085b90dce2a7459845b99b0a02ac21a8479033652bc0208d748ab3038c0708d62808336140559287303e5bc433c866d0082130a02cd34d2a8901066c280ab250e607c21a8059008234242f78d068083016402097531b0a02acc068509250e10d42ac8d990bde33cc697951f29361e94c1291ed19e1156621a814f00b20104ba980ef1b0a02acc068509250e11e4c0f803f0e161c34025808d1b9a44ec07a810f02c6156403e8d59304a07f411185b927e211842328d948b7333dc02cc0412ea636140559287303e5bc424c980d0a1210d402c80e31b26341c696951f0f5e207c2dc405980825d4c6c280ab250e607cb788499086a066c3eb8d0719f221b466d8181137a1e8c8f688570f8e069c02c84eb0f36)) (q (ReplayFast.packedGroup 6 0xbe37f8929130a0f440e682290d6e0b144c58edf11ca1fbc1498999052e46bc1218113305200ec01c802f007a00fc24283931f523a4c7f78dd31aca2324104825301a602040a89087093a02943ca87a90faa1e2408d842703a126660f088111496079c4f1498b8dfe1c944f187210e4a1a5c46e89de930b073449482c507a21adc37f89850e42262c34b8243022660a401e88dd1f52072c51f498b9496291440895ed03c21f843f59208930b24a40e68edf11ca1f94af68934839b073437f8485132223ae34d805e890b1a5c3b041cd839a120e37f8948839b23d41d789850d2e0e4c49488dd039a2ba44db84830c6e46d44e6448392521a5c35b92110582078ea8389cc839b1a5c47a88dd130a0e4c01c803d133209ecbfa863719ca24a41ee86b7045a469c446801500da044c0fa803b007e262c0e687230e4227b44fe8a2921c253d450c41cd92520f7435b822d2736469c446802f18fa4e5447286f505e646cc4dc88eb1382270c24284830c2e18940f181cc933324a411683dd0d2e237400683930d6e00e401f826113321afcb45867f131611fc9cd4999858224a411683dd0d2e1adc672898b273611fc33f86df13324e5417989b9090226ea4ccc92907ba1adc116939d0e3e52c43a1498b802a01b408981f51252262c17993950e4227b434689fc931726e434689c0930b0e4c49486b707620eb44bc822d103625da49ec11300d201b41d882eb2c5d24863508039007a00fc4f446ff822623e4483893d0dfe1c543898a168dff248437f8039007e0f84b6c85af09751cde089873712dd25f60898069007200f403686a1046a0bac13d492192fa0f44490497d8dfe044c4cf893d13465b14467907f22b6266a490c913127a248437f86a90e2a16dc957890692e70f74517493d822624f44b988cf20fe33744cf915513a125ce66f85af255a24d24add6e90dde45ea49ec95b0dfe1aa466f85af12e65d84089803b007e53d449e497389ce1a1408988e511c221fc3be86d9138a1d6416083932c5e26a4163898892b7338449749598b6a139c834493d934a45544eb46ff92861bfc494c11311f11bfe49e86ff11e91cde8aa89768dff1cdc37f89c12136233c83f915513b91bfe035806900da01bcbf582290d6e24a43a6806b00d201b4037889f0dfe235c9038959093a4244a554959913e233c83f915511ae1f9449482290d22096c0e589b48e6f24f4089873712b226744b74959927a24a439b86910d6e256c4c489eb04520e7c4ac495b927a24a439b86910e26256c4bc839912e5256e389895b12191cde08988f9126a0f4435b82ff2f720d4401d803d215e0e4c494869114221c4c427922f251e0b14391898313161cdc4c2493d8d361d4402f4929822624a449e899913e64d9c4cf89b912fa0f444fd868b0226267c35b8039007a4c9c4f3823504f60e8c160950713a1272635d97d6933324f44948a11007600fc50e89ff1392263c3508a430d1627644cc872329ea28b24ecc113135e0f844f049998e2e044c4d786b7264e4a3c4f88393046a537a49ec9291422044c4cc89d9133e27ec4be83d10e261a2c49e839307564ddc4f3493d9f2e24f41cc89e693b300f401f89f30072300c4ec89e9ac6613024ecc3930756276432f86570d1627ac40d89dc93b3044c66e89a3142e27644f44cdd807e00ec27c85c30a6d300e6018982945f08b4be649999252044c034806d13fe263c175803d14861c4c66a8113135e00e413b90d7072625cc4f849299422044c01d803d133228bc4d78a430e26256c4f890af05fe0e4cbdc82c507a224a2517ca2f022600ec01e8cdd215e0bfc1c997b906a2300c4cf89fb058a0f449174cdd99ba300c4f34cdd8d260e7c11597cf19b925661ee895899bb044c01c803f133e48ccb4589590d6a26824cec9a9133a266c3899686983f0e7c4ac4c03807e5fda517ca170e26044c4d183a5058a0f444ad922f13d20d4417f97b89333044c517899913821adc1d283d12f3a227a517c1130e2e0e9c51789a9253a072c46a87fd271a266a517c6b72136233c83f97a09423241c4a18a110e2a044c036801503e620444d586af13521a2c39283cd0a1a5a8c8a7899d12de0e4c11a869b29bd284638a915511c21df4b628a1126ce28bc4dc4be789161a642604a2f807600f44fd850d113e279c1c990ae9423455447188070d6e0f840368113002a07cc3928a110d1627b40f397d494231c541d1928e93e71a6434d897c93db204451f49d3a2f626fe3f996e8937b1aa41f192ae913310a42db8ce68c8b5dfc32247d9a17a41fc1ef93848cc31a6402f41138fb225240898661137a451c4df8c030e2a335444c89f12bce278244cc6610226300c4de8231137e2264467907f19f924f601d803d2c5e0cec160892986a248ba44cc715007200f4be296c507260e64a2a89e68fb3198408983b10fb1198647a8113137e198438c8715113227ac5548a449133044c44c8c0313ba0f34b7395f70d521ad435788b1148a33dc5068a43147e192490a489987260e5c7cb89ea8cc323d40898c0312520bfc44c8661072e2432330c8f51252044c17f8c030cc2241cb73890c8cc30bbc08982ff127a26fc60186a90d6a1abc4f6866113e6275c4f089d32356277a4f6c2ff13e2272c4f649f399ba300a4e5c7090d2e19245f38742927b272c4df8c0313c6) (q (ReplayFast.packedGroup 6 0x135433f490d96f62dcc2da8b7e917346e445c49078d322372325c64b246913b60b484ed2779003e023800f03d520e6018896c88930e8c1d28a7a81871e8441c80c30012112247fc0f72a0110be209845f085d23e601880df0f0d23d6233803701c605543c248ef8a5a11e439e843b08365482426ca510d3e26323f0c1a126c25e3a39bd0311cae132c81b46ff81b65512330c46708de411a290c1690a4e4ef228dc0112d3a50321d3c6ab10fe212c26f9292858f0a2c1448fd68527390c71d82871cad078e5a485b5166904f639897e4822708ac1cb969280df0eac199406d80d63dfc1fd8f6a80d7101cba3406988d210aa02fc1612ea100fe01a9350807b053409c403b89ce137c6244039875a42ba017c5210de6146a00bc27704fa06ec0ed4015802201f48e782230e85004e01b84a108ce49da008c11311f2005c330801100260b344f095eb1485004e1e18661073208b400a8cd500261d6444f87550b5e1bd438a971d217a20842048351198e285a008c0111219005e0898293002248fa009c015119e236c85e882706da102417783512f71004601789510022005401d803d215e0eac089806b00d201b403794a9058a23d2008c0170bba01ac009813d002a01a401d803d215e06a4008811301920eacc14806d00de52a448388ef12320f2405f8e3f1c4637f41bd817f1c25005e035801500d200ec01e90af0352044c1d5982911de306c7b1401583c6044c00a806d00be0a4c4268637002e294c52286390dfe292a00bc017007227ec00b803900be27fc089899f059a2134034806d05d600f401f97ac80732134089806900da017c175803d007e1f8401c898f12de262416697ac80732134089806900da017c175803d007e00e44d497e72f5900e668083a711fe0b1c1148039007e12ec2d7873691ff1f84089806900da017c1758d0103c600f452197e7077a3e82426c05f002e340442688ff13fe1f844c7921f148523fe42680171a02078c47f8a010fc2264490f8a448fc3044c034806d00be0bac0f1897d0fc123febbb93d2909b044c02f8017109a34040f189b1135e26844cf87170d5651b44b7897d076e2482475c66b0eed07d638b839d2dd5005e02f811300d200e401f806d11d6005c1758cf4802f21340fa805f141e23ac2738a0700de0a4c03686d319b6005c32a48eb909a07d402f8a0f022623fc4d041f58226017c48989af09be1aac0f189b10d2212041498d01002a00f4036892f11d6235c425887f099a1b54220863712525a140fa89ab0c423e62497c03f209523ae34887170eaa1d4c25388ea9253044c30989a89227244c02f89429227137c47fc05f022601a403682eb059a3fca475c03b007200f46d983151b91232633e84c091531c5cb7448999f523a4c18a8fe4909b178c017805f14ae078c52c8113136634049e988d710fe55c40178a57022626cc166806900da0bac01e803f2f5a291a0e8c18903223b0200bc113002a005c03781d08fc30edcb17405f80be23fa330c1e31291017e0f181130cc226c4522871b00be1a6c4c895ed03960e843f187fd271a278a330c03f005e00e43f08661144221345f38a02909b00bc036806b00d201bc52481e3113223ac4ca46618e2e078c089876b00be0efc340869b0cc221344d48a1713120e8c2db82290eb6235c2f187ef141a46c44b1484d8cc2044c0f1805f0d3660a442689a3113225ba426c1e300be1a6c3408717074621344c1978b0c6e1baa426c3a30e2e57b40e588990fc61ff49c689d48cc3078c02f86990e2e044c4f9899f13f60e8caf681cb0fc61ff49c681e30cc227423f0c03f007653d4017811300d601a400a801700da01bc0f983651022115c3f0884d13ca3f14524484d80da078c396805f1fb61a6c31b806d022600540f986d1109a487c4f691b513b921360368113002a07cc4bb91b519e51f860368113002a07cc40881e3007a26a44cd89ab109a017c34d896e8e6f4bcc46b87e5248624d2213c5530b39078e089806900da078c39b82ea83c7044c21387372fce078c01c803d0fab3f946e982511f511cde0f18484884f078c01c803d04ee23d20f1c1e319d2109a399c3c12bf91bfe0f9863283c7339414985e303c623ba2edc75f0d3e0eca241c22d2f81109e149806b00da1cb424185db23820ddc1b287450bc6109a2edc48302260a4c99f98290e5a01b40378fdb0caa1af434b86e883c71d3c0f1811311f224d449789191152244a24ec71b2639120e149872d022601b40378fdb07d21dacacf442785261cb40898015002e01bc30686c324fa43dc2294293805e25420f1c02f0bae25420e8c6c30e66176c229927c805f24d449481e3045a0f4435b811300d201b401782eb052658bc1c991a7116200f40e882cd007e1a0cbd696168527078c1b3892903a20b341e8811300d201b401782eb0d6e1d9c01e803f07d63e8c7f384271162120c4c4829313b9120e34186132c2d109e0f189290d6e41fca84873683c724a40e882cd07a2044c034806d005e0bac24186b70ece00f401f81e3155224f44f5897907d627347d18fe722aa184ca3841e392520744166811300d201b401782eb09061adc01e84272c5e44fc1c981e311fd109e47a88ff126a074449483d12bda1f8414bd07f2f1d0a4e1cb96e684a71a0c1e886b7231a44c48a641d1805e250a0e6c2f32729) (ReplayFast.packedGroup 6 0x174c49385bd0b2213e429992910ba651f431598990c0918ae2ea862b006236f46f385411bc51f9e047817c8fc700c401a8dc71b9615046db4619843a0d922e5c399078e44ac47090970efa1d5c37a88de8a3b137c4d7402f805e24ec28e891f0ba6249c39384470b96488431388e3139e24122e5c5d7129d14762ea891683630f0ca19402f9276251c01781b1250a00d492b869f12f6261c98b888d0bae41fc8cc8992836300bc0d8898104b71a7c92b41b1a50a5574888869f109a261c4bd8a47111a225483f884314a625fc2ee899322b625d2017c51d005e0e4ca87891e805f511428e88610d2a00bc01880350fc6286c52085cb2222543c3378619112e1fa412a825b058a198c11589ad13de47a452a86050336174c51581b112cd186601a8037212218644e386370e821d2419693e08fc700c401a82cf04aa1f8c3f3887d1086291c52985d514151476a22851d10c34a14488451da5b200c401a839312664c5c44b87e904aa0b3c4a0402f8b2200bc28e9445143514764458a14805f16242b69285006a00dc01989330e321a3c30d88951086218428e802f09ea16bc4fb96b50baa28ac5298a0494b31a6c9138a212429222e523888b28b9291e3418a4694af0f34b9a4a53806200dc240868709be12aa528c8c522464882525c13525324322524c2c12269273e43284f52c6a0d0c2a643e187c2273a523c035006e18e430c4a459f6a4242521c717271928fea47822313d128be389861a945b03fc0be4a298f560012513d05509423782008c0113071288600897e0943b0044a314a19802259b250bc011224928460089778891f00442474a0f8022467a11cc011047128360089196940f0044b224869802221a2501c0112b6d280600891ce93ff0044a3949fd80224a9a4fdc011254927ce008939693e3004498345038022140a4f6c01122e127ae008902893d3004490049e78022478a457c011115d06be00881ae93cb00448e349e3802241ea246c01109190ba600882e893c3004489d49df802243c24eec01121c500b6008802c80fb004403e49db829a55624ebc9d72b4e578c0b281ad2c1a01d403980e90b221bac4e186492e7a1ba433889db03ee0ae42eb83f093b700ac21c85bd2521275e4eb837b035a175c1f649d793ae03b407880e9138627641f883ed2bb60e1c8579077057127662eb81ac93af27644eb89db0e5a1d0c3a08601219d276e4ec83ed21ca4b3a4ecd0e506f606b40d4859b244a1d124ebc01113a25f841b1816d066a2756384874493a3018c0d449cf83ce26e24e6cdd9049a3ec24e1c6bd2ced270638596ff008126ee38990dc9373447c891973483f307e496b82190e9122f6303871b05e222f24dbc70b0e0e5b823a9c65f0cc65e743a949b5af3a5f124d9d1910322062476949b1829a1504265883c935f1a448fd496f809225ba2dcc0db0b7126ae0b493bc83eb0bcc0fa463d809218f24d4c035299d2696346965e848f197c12349a38d365b724d0c69b2de90c6e347831a93071afc4c1423f813608fa2acc0430ab1267e34597c8933b1c5cc0c499b879a61aa4ccc15f29fd26562d997a69323510ca814005828e0012037c2ff00dd263e06a95bc8183034c060498d82ce05a43a4498b87b6590a4c4d5b921d9261634c917e9307121cb3947ed8e96596212bc68904ad0f261e487ec92fb0f34afb462f872e18ba441c5b3110525e63439646800b03dc08a4003894200143ca80a50006002400945bb8b7614249f5497784d257124b7c0e31a0525b625086fe92a32d541cc83a51695250e7ba83fd1ffd24f63988a9a91f71c8caec48bb8d3a3d3a0f6c0112d3a46520d8d09502e21f1456b41ab809601440d8849109b61afc4a28931117606c44aa8051009612440f688fb2332239447092070efa24f44a181ab1299250e4aa88f311f64664473877f1286245427389510b6224924a1c04b00a206c40f68955092222ec47d919911ca481c470877d127a46fc4a6493da42e245434284bd0846507c49c48fb83620144025849109b61b1449f48bb83620144025849109b61b1449f86f5036225544b68051009623cc24895c911f6289c4d388bb07ca238c403930d13b523ee3778051009606c44aa917b11ca21fc24895c9127a245427386872cfe23ea49ec1ab129a1c4c49c41ab83620144025849103da130c4aa88f32b92018c030801b00320134853893d075e06ac0be83ef12860684633496d8bbe06c24b1cf131cde06147c849499e26062c73747df83023832270c4f70b0e14ca0f6c66b0cde136a0d8c95511e606c40f68914894b06240c88ecc83db122c0308019003e019cac3843b09f213842f341b19262247435a874d00a2013c00f804b00ce126426e8481087225240d892311cbe38e46768e5d108e212c2f384a50826117c84288e50a7606dc97e9329233211343ef81ec836313744a48499009a06c478184a7299236ea0d8c4dd129212640318061030a53244b184a703623e024b1c06300c206c46e14949809601344a44951809601347868e67030a17e24a4cf0d1cce018c030805103623e124a1c3e307be273a270c051009a161c398856a8177120427080bb099d24f6030801921a124d65a98b4d088e2d3a497d7830fe65d8211fc011047e56c2494c1690a562464490c7310b3924660b493d88f0706d43c1491389b2)))) (q (q (ReplayFast.packedGroup 6 0x21f46f4849f1bbd21f625084a3209d1f568258de5094e41a23dcce4509963fc2332c4670005093e3ea824f1399123eaeb848f0cca511456b4665891e5114247811d151e488c8db88e92ce234ec39285d52d562c32247c11d0e12123c5688b3115121a5c2429223063e2cb440b8743240e18dc33291bf1629199687091f315ed123e3dc8a7323e61c2434b8485237e0c7c3a18637091e178c5338a6f14ca5c9c534448f890a0e4c4e5811d1a760bbc2478adb15aa2b4c5648acd0e42438443e8664891f12141c989cb0d2e047469d830106061c341778ce906da488c11388f71516123c5404ce9902e46dc90388e919d21ca46838b3d1602438458f4d078d5e44aa674cb3715f6438458c47b9823a0c0c0d681a10f722b5c5479223236e23a49958b4723e6178c2f08afd19ea341c0a18ecc8f731a5c8df89cb06021c24242831f0e8618dc18183930d2e047469d870d05de47cc3dc8ce906da044c11388f71516123e542848f2e4e2a0a674c817236e212c4748ce9159a2c649958b1f0bc2178c58988c1160533a68db88e9102a219440b920721c22b4c59b932b167a17842f18b231a2a2c223dccac915e62bec5408af924461c6430491b70f7223a457a932b0bc22c021a4c7090e1a1c3c19095d719d1047617f834915da2b1c69d8d170bae575c5778a7f0e4a0474a228aea823b4a1456e912d11ca21fcbb1811c9a2f0bfc69d83031a2e2b9453181ad07da493268bcac70bc22b8c5318143026a34f21a4c2ff158e34fc5778d3b0692222644488ce86930bfc1a48ae5158e34fc57787250e9634ec181870f05de34ac6a38ae10e2a174cbbd85d514c6050c571817115be1db409a84f511c6239c43288bf0f864d7468b4d479a8e34aa444d07f1111351e17f834915ca172438787090b2214cc19197749a570bfc56e96c515c2352417f834915ca164438787090b5e14cc69583232b1e51043a34d43886600b21a4c2ff060234ec5638d3f15de2224470877d11c6201c472887f0bd21c94386870905de351c6a485b51a862b742d581ad1aa22b9c3458713113e4a7453f8d5315321adc6ad8d610d76439c113920f11c6201c47287ef228a0d226b0cae903f6079c7aa84030691356e5758d5b2cfd354e386870327f643a45758adf2e4a2ba26a8caef0c6e354454c8d5315d61a1435486d51ab717bc7bf4d538e1a5794573976514fd354631b8d2d2ae22ba43248aea9a934ab45734d4785fe34fc1f64d438b6616d4570914115b934fe17f8d3f1a8317845714d3f85fe2b1c181853b028634fc09a8a629a7f0bfc2eb8d3d95ca517c53143db8e462b3a1eac3d507b60f5c54b43d594ba0f545304d3b9a760f141e08a609a770bfc53183cb158d0e7e1cf822b0d265b941b64b5385a62d4a69cd259026d34de246912e983f08ac60f4d3587f6490a698c6c7263d34be115839f103534b697a9154905311e439e95230e224f2420d444b882620a441793dd089504660a580f706220462000c49f08ce037c275885310a220bc8f280012a5534ae38785309a4f19e433984da9a4b00cc9dc42a5ab6a5102135c1b9054a013c23d907704d61234a154d238a8203dc9f74d2182da167247dc2f3072a1c5c47d4d1da392102c0a481570a8d34667098f17030a3aba0e1c2190385345627a872b25f50c260118308838307040fb48938852224a689cac916020f6456e4d1187aa2b6a686c12d1e4a05fc0c28e1e9a1319b43af4d0795ae04d45934a0b80f2048c5054b558b8a2d548df4d05ab5214d2681c46d0b053406075807c861300841844cff8fb222042fb4cfda1325e3a67bc04f043201f25fdce63289106f60de81dc948b5cc42148a448ee302fc3b84bf197f6137c5f84cf589ce13745864cf396622bdc26f8b0699db1c6430b4ce98e120c04bd8874298af1cbc32a4893893a224c8484c4184a2184c545403b8076310462b403b807630fc2728c3a99cb3ccc7a086d31e89030673480c11bc90afe338866b057d3386392834899bf0844a9a4cdd8a525a0a66dcf671e9a0c4c7424cd580f601dc2ce4c318d6a44acb9a914d0e4a30c2323c61308d6191a18dc6370635331e391930898fb139c9b04c33892a125c0164c1b8602076239ac4ff0e69300e9ac8f0097cf5aa48ad4b558cde42525a9c87f10961394b9182d1099e133423292e4969f0bcc1ca836c969b125450c48d18bf223443ac49af8e2a26ba5a5c7110a62108c0204aa9ab465f1a54dc07106c9126e354822b059e0f1c1cb950904b24e6c458849a94ab0f34392839905ea25f4ae988cf281d291e1d2822b27252906396921323825ff43a14a2f843e089419b4a2b8d0e139cb904a1b8d2a44a24dfc9bf2ec12856357908294175c0c2994a05849a53724fbc47b0837106c21d49ef810605ca4e3c221043a09da4d6c0e929ed264e0a684630a8216024c3c0df2a8926061e692452f3d237e35584e511bd25feaa484a127cd25ee07d956092eb05a4296954a92cf086c199494f8e5e2724324893b88821d042b68544922330cc8d58c2a84b308ac35482cf2d720962482c6f52f89237e2f996810da9225e1e581a1081922562448420911b00c401a803700663a346d784b71d15222e342935f2ec1218601a8037109b1a2c51748438b2218ae396874484ab00c401a82cf04a900be315802e8fd3270cb8f83f08c57) (ReplayFast.packedGroup 6 0x3844396878f19aa1b4472f8ce50e865a14834816f06ca1674185832b08ba272c50294e7041e3a946f297ed034634924e5cdd31d26272c7f64df785264b4c766873f25b6399c5f58df71d153b3614992d31cbe3f1c73390691d160684ac44db1808e36c46e98fef1fc63ccc1018d6e9d5f06040bf8e0e9a333464757818102fe37f2757ce2303163b02746c0eb002938bea5797009a1b3b34717818b1e410b1e36883bd07724adc17f860d058d28be5f58ff2939b3c3c75289cd1bc926ce4d98f328527178c14947df9d1a34343ef8f2485274b6c2c88b55035a15b47578daf05250b1eb808a2f0ca90a4e5378a6714ca29b453a871323990a46163829305223fa278cd6670771397e7c98f628a47397c29185291ad61c42768c325251538c676881911c613c5e7bc8ecd031a3c82782c30b07693c0e31c8a8c919319c44644ee1b01a3aea76bc4bb004a10ea67bc5ef2cc903ce67b82af01e53b1686681c1066d3af6b0483ba9d7719b433c84bc87f70fec7ae4eb58cda19e42624c1b98360cd26a1c44915220e8456144b989f2270429b84b91cd9332e4e08d89021a12362468d431995397e4e08e5e9837306c19d4eb386f60ee2757c5911ccd0a461488fbe93c31c3438589e09d5b019c031859c9c332e0c70c84df171d3a560b493b49b1701146c543f98cc20fe4ab24e9188f21062746cd0d1d79106e23c841a9d17299c5348a6b14da302c53a4e0384de48ea6b0ce031ac23e7c1058fe09d13168433f4e858cd619dc33996b304f53a0e27683271cb93a061118d00858f0b1c1494d27a936349a73fca6509ce29b2142c2851ed23de41fa8f6e9cf74f4473bc7e72129358e336867b04fd31fe6b1925a98d3098c138867e98bf317c63f8c5f09be31a273ac16921f64efc2764e73ab0e02ca738c66f25bd375633596d282a337540a84e6d821a5b52733c6d119e633d42728af088b311d422c427584ca09d272fd3c9097539760b4925a9ca71a842614e4781e654b25b8c1bb03b9266e4cd8b65078e2dc2646c6a9191938e6337965297d30b345f44ccb805a0ba421043f988d6119482142859c7240041fc8ffc848b0914142886c861f332c73f8e81061e3a0a720ce911fbe0c4c7d24dc3a722086c133928b0e2136c60198037006236c206ac0d51b8538fe82b845f209138e61fe8403201d387e0c381851ca5362e0248d8a82a3054473a814b1d0138665c18b869c2301240228f049c07358470140d581c203526e1c0d501ca03746e14e09870a1c426ffc5530c6934ae19f83451f91319e6958c6693c3043c4f04dfb8c1e48a23e6c0451bf51f2e70c81851d69129670484a51df5198607181a70f961f343c4896f0cc1371e0228dfe9a2f03846e34c6798ce345c70881911d59387614f82e69b4f369c6e34dd5829e375270bc3770e21369e0728da69ac3083c103820d1ac23eba709c0370f121e54253952b001249da701ce031ac344146b04e03841208447d34613806a184c2359496883b1f4420b841c9bff01240238ed69bf7011c0218dfa842b013c10a807c9997332c18883131e9537e672381871bfd37de7b08f2f02fe3b826f8ce451e66062c7724dd19ec639140c28ee493673d8c0bf8ee48c8726cc72c8f7f030a3c0223dc47b0fa212fa001c4a12a92000c3ca8643105e10c211ecdd1047937be01994ca9bdb3aec0c38f3a92ff119c4bf415182a2053c0a38ec29bd3038c7f94ddf9bca62047344d01809634024b6cf331ba625b47f74dd19ba206040bf8dec9ba339d40c58df09a57345c6958189030e37da5d3cb51175a2dec5d3965b16d936fe6d4906b08ca41626d4c46f08c2418206ac0d501b6038c6e840d59b7e037c7b040d381aa36a40694b8389ce13945c14dab9bbe38ba6d4c0df01b236a2069cdc301a638ba06ac0db01c603546d54de79e4e38cc0c58ed29bc33afc7878e0f19e23c226efc4a51ef1377673481851e1d37560aa81491ced372e02580e700f9372681f85ef2071371e9c0937d1c8136ee10d8221066d1b760d0862e8db71b7432b86da82373d8c7fb811b1b7317bc7f9411b9c8a3d8c7498ee501aa061408d4db7913e1c4c9c340c7818e03ca5f8c2c117e23e526d9c6c72ca936be7a08f8d02fe3c3a5f8c40508023daa5f5d00b080e3e3211ecdef1cf606147394099847a026415c4be98da22fa45f88bea9b4f035c7174da188c2416a6cec05108e601f26cace1d030a3ae26c6c1c1219a0ce2502cdeb1d5661cc3d58797140a3eea6c5c0431c0d046e0a790ff0235362688c8453083e14da4edc04513b5361e78a81851ce125c616782cd12e1084e157821291eb1e9c47a4d858d3246126bfc0450066335c3bd85090f62167429d88b49aef00dc93b4d6f88ce47d26b6c467082625fa6b5c66d0cf213026b1c32709d935866b08d63041e08047e54d639ac23ef41028fe09ac3080c108820d1f81356e7e682011fc5354e10896629aa3285c23e928c85470a8c6a3c21503e5292e3918a4a9a7f389c78c818b1d8934f69b58ab1072e29ea695ceb31e36061470b4d179a2e063c0c1818d1bf1345e633818102fe380a683ca71236a2982674c2ad2555144e52f81a11575002e6dc84cb1b4d001e8158513000e002c4bf4a2799d2289c8224ce98946127c6ee49cdaed2028a4e5c515094e2bca43ed6b50ebe1a7c17647d58faa)) (q (ReplayFast.packedGroup 6 0xd94a638d6286cb271c29381690e220c8c1b249cd9c92061477649719dca061c7f549519b8a3e442518f8c8faf1dcc704411b8bae046a1dace5f1b0e37443698ddc84730abc92f41dd86fe0ed208dc09903ba08e4860958b03ba0264396811b0da211f411c859d280604348608cd50fae1dd4b1287e68faf1cfc52042398132168c04c872d03ba270408687e70e5a02644e087d7047202640ee811b08fa1cb43bb85a90bc619cca03810d0fce168c04795ff060a43440308cca847302642d1872d023602644e0810d03ba1b4411c8f1d070a1f9a11cc5970e7e11f439687770b5219cc3658239280e043479795bb043e290244cc3fd1fd50776396811b01321b4423e81dd0b3a500c086873f19aa16a42d1940714820e1444c8ed702f9226604c811b08fa07749ed90c11a42178c92885a31f6e1f547988a64905338fc3ea8af3132a2bda330c6770cd609ec742952e8a47034c4e641dd835a077408d873f0e5a0264330848b23c2148c294810b070a3acc0be80232f620cec69e8f751fa2144a330c1dd02361cb404c85a90b4614dc4e093c9070a58aca2041dd8e5a02643bb86610b4619ac365875f01324f6c2f181ad03b912e6182802c883b2e5c5d685b7170d077692f85a31d15046e04c85a302363b8c245809903ba023c3968ee10b5233547568743021a3abc0b7802d2082167208dc0990b461cb4771809903ba270408d87751b1212e208dc72d0132270408687430b2e3b8c79491e10a12077404781ad27b61b443bb8cbd1e3a19ac33b86cb2b9e107441482391e5e09e408d848d060a190c4a8411b92e2226408d4f2f811e0dfc0be4d898e5a1f5e1c28f1c8497190c12541dd835a1cb404c8ee30fae33546c490a70b46430466a848b01321b4425d8e5308f210ec176859d005658ac72f816f271e07747e3851308923f426c4c5a31dc216a415847d781321cb47718661091612640d693db23c23ca429185290e86042c1c285e30b4636241da89512ede377406983211c9e36fc7ba90191ca237642f787d6876b0c7c1da4ee3835a02649ed8ee321823cbc2f185a324a21d8c4acc9591e63399c6ee4f2f81323b8c2d485e319aa1cb41588f219cce3662771cee3035a1cb404c93db1e4216a42f185a30a6e1d8c4e093c9021a2564733838502fa02546eecddd1f193c863968f291dc602641bd85a32c5616a421c85369dc706b4396809927b61ddc2f185a30cd61b2c3af925f1d153abe3a1871102de4fe2745c64312b127367348de50102273271fce6720d119863bb85a327bd0fe6330956507f238fa6fbc6d32095122625d869d0986122421d40998bae0262190d62d14fe0e945764099813247cc04c8f2f1e42430466a8df702de285c39686cb0eee0c847718eaf09164b6c88786d11e620bb49d08ecd1d153cc67908df70e7e4b6c860910f1b2a3cc2757c4872b910c867908df702de167423c8cd51e5e0d9439f92db23d24304887872d013235ac25d91f30da25a6c2cf82ed07720c846ca8eae9e63178c7454df79e423354368809921823cbc79891f31bed3cc6c00969b05d937de79792db1e4247a4860910f19aa026438785e32d360ee46fb8e8a9e5f02648f98f210bc64304066910f25b603547454f25a152106c25d4db19ec60ff47f14d6fa01235bc79a4ba79b623f0a4a8c951174e407c7ba85ef20493c868a080989e371c3438585029dc74ff4a7082a70e1d3b36c3298309d5f093c52d49e180964ff404689e08a531a847298529098132f6b0d8cbd0eed09f6350827c9b4f3c5477286d31e1d345e68b8da69c570d141a09006926b3c0476d833d1ddd0bae3a190fb2a410a4e18a8fa88497386480f8ff320b23ee41258934847303bc88d8065002902662eb8eaf052602643688cd521821cb471585d10bc616843b082eb25b619ac3bb8e67047203546ca80cb019a0abc012953d303538ae2f18e6701321d8c4ac8e2b1d5f0a4c30092d29d5739a47a0818b1e1d390e26f8b0e9c83390c771818b1e6125264a48f429c574b6c6d74e11854e43625f8cbf11f2a3d8c2018fe29c0b1c344e08333024537de5f889b29bd7496c19184ec9bcf03bc00a495994ea29944ac8a6c9b2b397c672817f1b5e26cc3698f149a1b2fac7938ed3031a3dfa63fcdd31bd61b4c6f24beb97d63cf40c38ebe97d7060c93f4a05940a3a4a469c4d511a5281675586d31d49026604c872d140a05a429585fd30862d4e937859c84eb09d49454a19865a1d0a502c09902d21cb48ca8c7e939741a47fb86d320e102662eb80988f9738ac3e5818102fe3812478cff71d2614547f748ed84da587243ec1811cd103566f38eaf1c42061475f40998bc60a4c8608cd50da203542d080990ba20bae17682eb0d964c7a158c7110e860c7c7ed4295859a0a5204cc29319aa1c3c06a90c10ba21d7496d82b1019a0264065470f8da21834bfd970085630a4c9698e67047209866868eaf1b2908e653488f114ca29ac4768a6714da3fcc7c68f410d0e120490586ab03460b345a9888681331b2c158809881ab0a4c8608cd50e5a035443e90c119aa3ab436882ed05d609b4133826f04c2452436582392fa6563c2d38a1881ab0a4c9698df70ebe4b6c33785ad0e1e1414a9e875f0cd6399c34f86d119aa035423e873f097e41dc19b8beb1ec2390428940d58ebe1a7c86080b701aa) (q (ReplayFast.packedGroup 6 0x1554741875d011e616c2ab853b0b8e168c2d088ed053a090c1d78e030556034c1588c671c323a946f291dd1e810ac615483ee853b1b441738e1d05060a746338e1901810a7e923829e855b012c746411b8bbe161c08d41519c2e0eda08dc08f09fe054413690a30a76155c2aa85531356046c2e8882924a6256208dc26d04de090c24c848b278e380c2d1811b05570aac86c4151877a0ee439892b68237035406982ad09760ac408d8791034e05446ef80a908c213946da8dbd018636b214ec29d055219fa145d0732dde4d1a047c08f2e02023c368847d2806604c0d994ae850f47f4143828b1c79030675280c121563c3a047c1ad011d063e1598365031a063c70743659c42064475f42b39cb23c040c58f3c856312ec8f687b11bc204e445a80fb1cf9054679f95451bc501ae035815082371f1c3e487b123ca046cabe86ff1c1d046e6da88b51b79023e08d85a30b1a5d44047415191323f8a047c08f05621cfc2c3811b0ba21d742ef8e3f1b5e26cc06a8be90b4201b415995be81e703cc7168ecb03163c7a079c0f31c36061475b40f3830205fc703408f85621634398847d02a2023c2c6975105621b4423e81510caa1cc42c3873f0b1a0d944d980d50aa6372c03693050bbe17840798635098e1b1ca8c8025019d03ce1bb80f307e50546702873102a21c3c08d81510e620ac448c873f13c2177c63f415182360d940a884b58b4603520a8c36502361cc41588919096a086410f873f0b0e36bc2a981511d0e3dac7938f591ea25fc43c144b5812a263a1b2c2b10e7e177c27442ad9d0e37147938e7b1da505462d7821f111a08640398beb02a212d4a8c80250192032c156891282a3371c0a88364811f263c0478a2e98ff03542744a2f931e0254723498f821a05f41bf940c89d329b453384e5145d0ac627487310b1a13fc0d980730561030e45a80c30f6d13a62ab84e90b46046a274ce5f02361cc46fe858d0b1613a237fc7c70f921ec48f29525027113a650284e901c237a2274cda70a76392445a87b70f4205240228ce502361bfc8f58c7f09d254e46e584b703fa37ac6bf957908d641aa274c4e91fe63914272937e89d3052416882cd1afe263c2748e689bfb286473146ff9cbe14ec7248ce50dfe369c0a480fb02721ecc8f2941129b91bfe6d381491bfa03ec09c84e70dfd39ee45a91df2a890dbe177811d1a760dba737c4ff215139262ab8d948fc30f4c3f0466581be19924dac6a9136923bec0f88ee9c47059cc1f452581be620a20dc525083536de3458db69bfb036c8f54dbf8d2e237224dc687093528b604a8a2c99fb1a14b914bed87a2462237dc3990df52e5e0a392fe913b03b45cb483982163cba152c21f0549148638385208ef31cc444e46ad8d5a4bba009c0df00251a8e06d8838876b1c5c5f642eb9cde3e440c08f4283a31de40e88dfd030e388a163c3df19f907765708ae50b662bb208dc5df02361cfcb808e490e6216342c3858b09fe503470282eb140a06b472f81dd029e4e7c1638d17076a42a470c86a30aa63c3c1688dbf1afd077639f81dd063e5c0441493130bb507762458f251ca60772724c11b0e6234243af866f281a582418f85da82371cc42c3811b1d2a4654741470f89fe0b1a08dc11b312e1cc42c3854f0aae177c9cf8e491cf64ebc039870f058d39ee77082c69c9342a406a8e3f9c3228ba163c711021a3cba08dc5df058e06b408d48298b5a3a4441442c78e62162c27f93c70d3a1a841634569879e15a2704c5570a0538162c697509bef0f14baa4cfd99fa0dba37fd1df0dfd37063928aae9b6301b46d88fea849b37041268f4c9bd741446fb8fee92f702244bd433d867e0cf476c4dd78bde61e202cc0df00b1122623c84892d0536262f384912129361e9cf94e12a72543424396ee9b0344b48988cfa9adf19ac33882b685af0b6416b807c86930cec1a4833489271c8c3b484930a95332e10d81de986730cc84a4cbda82a1b625d3cf031515077e60d81de972f52dc4194aa587720edc1398336948303640728e44938f037406f8ff28bb7176c1db46c98412080c7ce46a39c323fca25dc14f029239e21b2cba7080e0b446b78dd6849748649b8411b9cce28ba04cc099023605a407f953304960d949da81232776149c3968ebb256e1f9a1b2c24b0132046ca9985d712ea12ea125c099023654cc07f81690e5a092c9da812329925204aff85951bce3a0c6f58e7500de39ea125c11b013205a49da85e30132046c125809501fe497c8f4817c84971b441b2809902361cb44e386a304961dd407f86c90c1a26224e3d5330ebe1d8c3368e828d93046c04c824b138e16543688655043e1dd439f83652a6603fc0b486a30d9238144c446c98132092c1b28eb286535efc7ba424b938e0d942ca811b0a4e1644396809927b61b448e087770ce61b243888e8308b2463cc088329221e092a4e3c3650b2a046c293852d0e5a0264a9981690e86271c52083231bd661249e58fad0faa6104c228c709483046ca268098938f0cbc5524365823605a404c86d106ca1cfc4e38775148219b433d981330025ffca9b827a9483026408d83650da2271c2ca85270e5a05a4388838506523a0c13b918f04463e2c03e82d907d10ca6194821f2781271e1b2873f0b2a1cb48e087770cd619dc520918f1b010d9639687432a3a) (ReplayFast.packedGroup 6 0x69427f92b7083a0064058801f0b0e17441de95f32c32131a20ec1bd07790b8e0d2806d0b1a161c398858b011e18d44d583ad075e0b9c85191e909fe50346e1931324ce0ddc18390fd295a2b5c1568c67176e2d841e68cda849b1cc427f92b7077906962f0806d0b1a1cc42c581a5049a5ad4156985b083a0b8416d82e3037a0fbca96804d131e12ee63388f2883b0934159c731011e503424783b2849b069403682c10b1a162c1c9824d21460ee417082db05c606f46808a1707de013448789c9078e0acc409817118ce255c4fa8964856729344b481a130e109360d2806d0b1a162c12690a305660b8416d82e3037a3404a96953107de25ac026817d18cd0ace160873107265034177841d0b661c5499288cf11b642f441384bb11320acc16e82df00fa25ac089899689772e0444b8c20883b31745ec8bb90dba30e214ec2dd05be01f214cc3b9037b0b84171807c834b01b48518731011e15b4a068b47295a1e0c702831f1da60fb456b8f6b067e2232036c5e10b0e01b458a84e9083a06b434b92370e6250348f98587135601b427f808f053a4adc1d78377060a06f414c81fb2d0612ec0d283d3249912ee5cf8bf718222f3c64a9863079e072c7a6429d883a01b42c383ed053a2c7a20ec06d09d2161c2b6841d162a1cc427f92b707260ef48af8b1f14d20f4c25d86bb1606068408d8af28d770e4caf986a50ede23843be889f162d12ee0d083d318f612ec950870311ce2fd43bf87c3017e5e4225dc1a118f6319495084dd214110760368587162a01b42748587049a06b41f68c19249a2ddc5ce8b69133e2e62126c4ff0b0e1cc451183b707722d34af2891882371a442da84dd11a101b627f84e90b1a1cc408d8697281a06b42ef824d083a4c4cba8837705322cd453683d318ce3cb4375873f00d91076126873109d2046c34b940d05de48dc1c98299083a12ec1e98ae5165e2a8c518971c89770e4c274811b0d2e48dc398940d05de093420e829916f62ea43878b5a883b13a408d869707da0a641268baf30c615a494a424d8e6213a408d8697246e50348f98587135613fc047824d083a4adc1d7931306ee06f414c9683224e06941e981a1097506960d283cd07a22d620d2d37b035a3ecc8168fd91efe3fac1038047034a068c289831d0c8e341a20ec24d02360fb414ec29d07a6068494a429d8e6213a434b940d05320bbc91b839314c629c43878a5c85331b04374424d8e6213a408d86972d6a177c0d6940d23e613fc2c68299256e0ebc989975106ee06f4c31841d18ce4e7c2d0916f0dd618dc14e824d079e60ea126c24d1ebd10765c68b9516c62d5c5228bb2853313a408d83ed0d2e47cc14c9863252a0f145774299b0c606b414c86c1146a107214ccb8116be0f0c14c441d972a2e3437186372e4e2eca14cc3ef1efd046e27f84e90e621aec55285df02364adc4888b3305320f4c48988d5119e201c83f92a1229a3024640881103c25f54614429992221aec5528b330e2a0a641e68b6c85332e1c34885df171e1ad41c9928f0e4a2db208dc587154a177c35d84e90726046c20e83d305321c5437e92a111c21df4489d6c515ed1bf64898c48853331b462c8c830d6a0a645fe86fd195a18248a688e52aa62f4c3f8c9e12bc91bf62a989c88533120435a822d017e0a64656860927321a346554299902227240f0844105321fc4268441d96f62eb420e8a5516d9046e55285df0d7613a41c98caf175e32146378c5b0e2a046c34883c50dfa1d6c46796d717fe2784af28bd52dda30da552c6bb09d20e4c927891114da2ccc58392a1145f23843be899b913e2cb2488cb350d7713a42b6853b145e1aec2ef899b03422564552888120fe4cac95091991222322a552c56d132a17da4cdc6bb0bbe28bc1c9856d13361c549c488cf20fe299cbcf91cd16cd266e5c58b930b62423444388412e622ec235dca2f09fe13a42c387310ada122c34c924f0d760f4c0d0895913365df40d68bf30ede239c3bf85f70b5e42a4587855306f65b6c764499b83420f4c1c9899b154925660d083d312b12a9624583930ada2084440840b0bee0d442d790a909863a5441c8aa4933741fc3ec92a118991aee27f839313364adc1de95f30d7629d49c488cf20fe4664538499b872629d49c488cf20fe42f44cd979f270a2d92517ca770342161c1c9856d308e4acc5a449e18cde19d437449818efa22aa4acc5b30bee1dfc998491998a2327cb9b8c2e92271434614489987865c72414c36100f913a6398808f09d250344148377035a2b5c1e68b31111b52b47bf48298e625034274808f0ada06b459894ad1ec61e0c18f83ed00d91e0ea5683930bb616bc5398cff15d51c3e39093948dff0d4c4c046358b0e023c1c9856d16362cc4a568b450b664aca274c08f168d12ee2c68731281a5d441bb818f2a863dfa1f9c69527310d9684c96cc85672eec5af96ed17c90ac63458a8a8557008cb71429d97962f14b938a8a84df2e2426e8b90823716dc2d98c6e81835704510408f81820104211808f30121b4408d9801111e35aa08dcd990082108c382860d0da2162c2c682ad231e349cc208c5e8183177c2f08587053a046c04780c104de1d7a060c11b0aaa26ac14e8557011e1b4429d907305ce162c14180c08437086c76840c1a1460ab492a88ed1cce3774060429d8236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x555a5f9c5551cb90cf6695833d1dd52fa627b856a97b303dc09d4bd58da613c22c6c2bb22120ad22c5c58d0b1601f22b1c3cd0e4a47c48ac44b388da158a23bc0ef08ee12ca5e7c16524b52a6e0398a9a802f1a8400b4bcb82de16725e2d07f217a5f0a5cad08117292ece2e28b5e953b1c9c54e4bb198fa5d825d7d0550a823c325d6d4bb0252141c8544ba987ba5694b8e445b88b2116a5d0c46123a52e7e35f8487090a0034701924e907f20fc9104b9d816a5d0c05b4a018b32280222dd1c508b52e6634c84c2972b0f448c34b918d8e55a25c7c6372fbd193ea1e80a108fe130a326d73f2cfd113e362844f0c9a55a20f7c1ef0c9e3bd214ac22d07860a525c6c7830e892e2e1e397348a931c8c35a85ca868713d4223872711ae23548d988652c6a231488f83430c6e49042a44b898e3e172a5c3d0bd078659acb6b4b8385b6472cb7d95e52a72433471c4b8186a657821dac35307692dee1d9848496db1b1477a44fb89f64b425b4c0d921124dfa5b2d6af2bd9015e38c80568fe30b6c00687f08b4b54143978d311b6616945a64b638e5e1b1c1d3c687074d1b7627a86dc96c318dc5284b5f8bb61d8a518c70514612d6e2118db696af08ecb7946dd8e3a1b725a8ca470b592d2e3c183bc954b132c84e41f5878607d24a1c94320212936015953c818b442c0624a478cde19d43714a45866a1c243a14a3d8e0e1d0a43bc8770d2e436a51dc203041a3f0a51cc70b304e010251ac9ff0b5928ceb9d853294631c343858b4a9427284c78b49f5987a16d4627426f970609ba0c6c9f51e463dec0c68ece94470e5ca6d4a178376601a120c083011236b2087d3f707060904087802c87f7054c08a43f587ea3db41fd8f6482c30584a004a139426060c0bf8efa94273ce40c38eb893f306040bf8e0093eb4b9c6f642e985d24b4401649e593ca3a6a036c06d1c625a32400c8010ea92796809850f0a223a5a21ec43f087a01ec8fc43738e2e0bcc1b949a78a2a3a9a4cbc2691995263e8368f130a82417a4b5c7070a610ace73382b290270f5440949698d3a4f1a409c81315312596391895f8e4a2b3a456c8ad1689244e34286891521225e48988970bd617b47bc495d88ca414a042c087010a22424abc27113c9246638a87130e2e3032488cc7b12222fd2158c6930561244e44b90350bde3dea488cc91185a0f8464b4897a07640dc2f88f7c86cb225c1b2866d0eca07b4b608d7a912f52241b2488d950a2b3455b95ef163520a6af78a6090270f441e78a7686cb1d8c1b246dd85e60e54b4a43f787ee1b72372c1851cc90d961b286bb0dca278c0b8817b02f2204c4148f7530c6223459087230d521a1453683d3251e1c4c596488da62a2eaa414d69905fa0bfc59a8b21166229b450e8b2d23361a14472887f0e5e2b4451c9595080a33ea409cca1195e3f1c5d6959518691fce38a97c48dcb1aecb608f7514da618c1e983ed20211b2627c853286cb1aec1b28b3305fa2cd45908a6d145e466a1b2c6e506c9129e3498a4686cb204c35d836518a6316c62c8b7b233623843be889f18a90d961b286bb1666129c5a88baf17420f1c8ba839f91c2425c3be839e894f1aec40983651666129cc3183ed1999129eb6181711b122a245908b1523361fcc9b943658d36204c35d85e70d92124435f84a72bca2794113817106ca2b9434d84910d7e27940b896c3175e15a4c318f6c86cb328462c8caf175a2ff439183652d21204eb6086bb8d765fba3c1c36310511c3e38387408dfb28843a046e5a2be179a36ed0211ee617c480e46c98bce58a41f746478416191a274c6c12e3d10062b494ec87ef13a42f685ef20350fd620083f707ea3d6a200cfdd08023d7a131d5b329d619dc13195fa8d775fa47c785eb1f1918d60e997b68a374d1c93345038e261bb2060c651018113a67b885eb1edd131e1cc8ae4894f1a6c8a9445f88be16cc2da8c6288bf31dc2d88c9a856733d457e421b8082129c24f8cd0834b3c2478a86211db501b60368187030a395a036ceff0312383201cc47d0dd50056047858b0e62161c2c68039002a06942f085df0356006c092801900c20034868910f009a01042e385a300da0acc10d89248567284c519842913f1069600a80391a1200e400a81ad001a19cc3368587011e171c03686e30cda19ccb5f80410e161c3430686110c1e16342c387310b161cfc51097b1034a131c9da94d10bbe0acc22a82df1a6635c468f8d8f1a9633646cc982b0d92117ca9a44c7866e0ecc28d8e0880db01040368c9305c732a42148c6a802b178400a81ab0b16163431a8015007207b414c81ad056719cc33686e50e7e522a00ac039035a0054026804b0b46093676688f2802b161c2e880390c6a162cace858d0e6219e43368d752832005210dc6730e161c3433686e30c6e0694766850312be2594b93895c834b0ab4374406d835a52b46a540398b1a161c398858b00da069412689ab281a0b8c34b96b5098e086c159803909d10ace159824d834a01b42c6858b05c60934263c931037909362f0824d0b16163403681a505c60ee41c982db037a269c51d890f147a27d451942e3834a023c59841a580da163439881a505c6131c1d686972d6a5034274d26706fa1d0c36f8e88898f0b8c0d2806d0b1a1cc42c584ff256e10742f081ab0b16163403682e30e62) (ReplayFast.packedGroup 6 0x1c14128800d03da19b439f86730dc6093410f94c7015608840b7867900ea0bb46b193b512ad0a666a586730cda1b8c6d28d991b4617bc51b42519bce094202ac00d0e7e0104211821f298e05bc05580370e0a1834308860f0bd216242c885992ee20ab4439947f28fa35546a58055276a3b3414c83f8849b19ec0f6870d001a087ca99838f298e19b43b0873f0082108c6bd9841049909466b18250843f07b4336800d0e7e02ac02084230ce619e43868611043e0ce49b6832d1382131437182e3302a1c2a171c0ab001a1664171432d815618440f6870d043e0ce49b6866d0082108c33c84c1001a1cfc306861128fe07b4055816f0e0a19b43b0832d083a0ab43078d2708aa19cc33686e30c1a61147908b3e883b00342ca85d084a301046bd8da519b231046ab421f815600340b79266815702ac0f6c0410846094410f81ed18ca3ad214cc1491a3d07b610f841d001a05a438281ed0e86286493341ed8c1a0034128866d0ebe087c20e88ed02d211f48c78da3043624540f68298883b094400689c11dc209444e0841d0cda1d7c10f870b11da368c4ca821b15e51076128800d043e16642cd866d0ebe2704c0486730e1a0894171841d0dc61cfc19b4225844a0102171c9c1008218348c78da31b4a2494685421f8cda19cc10f86e704a201042118ebb11ea1c143af87432e02368c17189c12a3a4652171c45f05c6324a10fc2510082108c75d88f50c1a003400a86730cda11f437494032ff652142ce821f1382368ca4f821b126e1e6c6a549378cf619b413d98171785249628a949491eb0944336800d0b32164402084230ce61ba475d8e2f0082223e58d8b3908522bf2128c00d002a1c141288169308614ac1968b52802b162400a4251911e1c14128874285c70b8c0204251801a223c47a85a304a123d6339866d0c1a61dc10f86e92ff50946447800d124a1834307832d002a5dc412880411a9636646ab8d0b1a6635c410488f504b92496a45888f865a1834307800d002a5dc439f948d0082108cc24984530822cda196c5fd001909464478dcd1ab1071e3828744801b1c1400687448157359c6a584051af50036196800d30c21834308816728fe531407f951d298e4ed42848c6b01a6529c6b18041084619e433684c1015618443078af7165a24c45448d4f1a5200b40e3825100fe32fc669815712ed1a9e544849b16610036055800d294e1a9c33d870d071e19b43b0832d298e358c02084230cf219b42608af7178234a2353cc7f0659093659d839915cd003619680ab294e46543828741049a18dca6381670cf61c3430685af001a2ccc5968931165e1c4c37e8b310d4e31fc1c78a490cf619b413c8b9c8e170104b5b8b14865b529c51c80ab0082108c49b8b14844b24e44928429122902ae38287450e1602aca6385e90c1a184411298612c461424a3f832d25ee2d2a196d4c501a60cb402080371352476c4bb94c319a526a66ab81ff1abd25de1968041006e1e148ed91e51b22552466942258cda08943b080ab0e1619ec386838f298e358c02084230cf219b426085d706420fb46948d131ae51c2e05581670e0a1d04302824d0e1660d4b1d470b815618143828741049a388cc2c830b298e0cb412192f700aa2d2c6ab89a91abd0936339866d01de31b2055c5e9049a4924339866d0c1a31dcc4880ab12ee1ba46409268815708943858041084648142f4870d067202aa63bc5e9008260f46cf4b4b9a362d2a447c049008633aa196c04108ce11a46c842258e0a1d1463f8224800f119c003424d8082367c23480411b3e3664685800719b1089630285c10e0a1d1463b8363065a1d0411286050ce619b444785d30b46519463e948f1a02093263ec7050e821834640918e98ef0cb42f498090e1601042119205015509361268f1a8157010401b84231b3e24dc6a58d571a1611a40a98ab712462c5c05581c923b50cb638287450e8219cc336860d0dd249a422e927510e631f4185832d0656616402084231b3e24dc6cc8d671a16054c0728c771bdd31f6339866d0dd21c143a08c7d0e89320e2fa8a72990349d422e80410846367c49b8d8f1a16348c68f442f8f0a20ac2174c6ba90631ac2d18a30973b2f046bd400d8cda00345ce832d0ec131fe3828741044a5f8a5a5cd45029a343a447c6730cda02c4077888f04da0064a478b4a98fb1834c29926898ef081c1008d4c98df588c3a24c6d8dd2604a5d0c0d9174109a6134945a98d7006c031812498cb5d4c8ca4c63804e04925d0c4cb17412f5e4f0971089ab135435f95ad0dd12eae81c85f1207909be1378baa926b1b7cbc0433f926a0cfc5eb4c5f819a319a62dc211040608247cd41bf8ce206fa51dca3b1ab5315673785e698a739e40c28df498a345dc2f34c4f9fb238ac78045eba04a408c2f5901e83f73ac40c28e14837f06fc0fd41d78046075a61ec699278d30de237846d1b4130d601180272e8202ca617c60d09224cda5d5ce19175530a603980772965308607f87e69833023c04c4c119ade45ba369c6d320cd30361bd83b298131cc42c4874497ef1cc43b080150e892f5e1a28fcc977f038cabc46d38da641ba0fdc1fb03e5192e338921a83f7192c0fd4bbb97762efc0f38bd6973b2e748f08bf697fb03bc5fe4bff8ad61f442984bfd88ee3fea309c20b0c252fde095812900e2)) (q (ReplayFast.packedGroup 6 0x34af24969801a457a4afc00d2be5255e00695b292a7003495b4091801a02424a5c00d24b50436006810c926f0034a904925801a55ba48cc00d2779244e00693fe91eb00349fe48cd801a4fd245ec00d280d219e00693c890c7003478e485b801a43ea2aec00d0ab920fe00690f68fdb00347ab47d7801a262233fc00d0cfd1c4600687108ea71a14b8547198e622e32003c5bf000d1c2e68a911d118915262d4824688d7003495493fb07e1001e2eb8006883b111c8dd40078ba6001a186c9650ed1087e3b4805fa3321c8c59240078b5e001c2de805f043e553421185d50c8e10744e4830d16522c7453a8b0f08d62d02186c54912ca0c34385454996262c0c2a48ae0883b183c3b788e511c221043be841d0e322bfc587897916891c6633e9408883b2bcc58d89791605087eb1b8a77163e2d24577971b1bee595c56d405f8b7a001caa685af0ba610742ea89c90b46087c02f8b29163a2c3c5a08a7507a611aeb9a88e310ca345456c405faa9a2724bd1896508d613a402f831d14d629c453083e114cd11ae466846a843f087c595441d800e16f420e467d8d0a1a4457e446ba6121db438a88e113022a1220ec5d3084616bc2d185d5190619f420e8aff16522c3c41f8978883b5e8c20e8393261611aa33ecc830b5e2c7c5a48b01162225e442088d72d89135600686bf0ce219f426a451f8ce219dc3714501ac06190a26dcdbb2c05017e274962100bd135626a84da854b0a9419b44af87c62a9a003c5d7000d06260c48ee6848f00343eb40078ba6091c003430d8e2a1a44b6285010fd9091e42d874d0b7a16bc2ea8753163a2bfc4a58b2914ea2c3c39186b507a644ac47288e3109602ec59d885d1082481c24084f50c0e1a3438c842921c24c5c4d28891117e1464257851f061a082c23682470ae634923a9d7090ea61c54bd1886326ca2b3a431d7a30e2a331a3f6cb0514ce1c8cb5d475394d22c5c5798b131606466c30387130d6a0f4c47287530fd9216e59585bd0baa087e5888a7716922c7c59e8b0112a616bc56d821f198a2d0a10fc1350e5610a430384810d221d2c38a84f50d62111c68a821f10ce218c0f292071082212c3f6885b117a4c5c87084af0176147c96182470c76054c69248cd8d261a44540487398624534585479b8d364aa44e1914280bf00341f8966f13aa017c54d8c5e8cdb19b45dc470d949e4cd2003c5bd000d1c2e56e8a5515911c16006816724f6557a373d14906390a7e86c800d01d60a7a33dc3cb213d1076667841d119e41fc8bd97610e4a2daa339c2611c22284a011c0b72c3a01cc011460da0fe5e7c56b43dba25a2a9c1ed44c5a25a5f2c4af446b8ce6233c83f916507462ad215aca5f074629d2003c0070569107666788cf20fe19e215ac5af0bae174c2ea82b5190629cc5a38afd168a2c6c5758b270e2a1a441ef8cc6856b00342d187490b5e017c15a8a6914ea29dc53087152f465b6215ac2b501aa384468642b5a8ca3652003c007043253642e986370bae17544ea82b50e8a1c7c39785a308d610741f68d0c88d7168c958839309890ad62d194d90c6e04ac09480710042032c06a8a6714d629945348a7314ee1ad430692208433003439d95ae818b08647624023aa7202d405b82b500460312003c46b000d191e6fb8611878e298a22fc715289d1156895914d0e4a2b52003c5a30bd2175c2e985d508be18dc22a86110c8e5c6c1f683d31bb640f481c902d000e3a82323c5a30b5e4c2c64196750c1e191c33cc3d32f1d191e470877d0c8e19ceb7488a90e2a2ada308ce9d20463cdca6090168c1f1aa435a8b0c88bf19ec1c985a30c6e117c3a2871f0e5e13141f68679247a0502262c5a30b5e320cb108913191a19cc3b4860f0c220f4c262467396922c445958b4315b61b9c58f4611af1e183c47097590c21117e2d183930c6e16bc1db83bd046a320c006845f077e0e44382867888bf117c33986a90c8e5e3a22fc45f16011c1638496e08dcf0d0c3ac445f88be2d2233dc00d0b3e168c39d955f08960c7c0a886799a1a1152339c919289e56ac1ed446b8b46174c2ea846a84e309c4b0e446baa7211ac22a466d97262e945ae8b6f07c22ed222fc45f163d191e3088afe88ab11545324611963a18345a2460f95e22bd45288afa8c1b1a1c47288e110fe1df436a96c51c851316470877d267629d2235c0d5028259240a1445f8e2a1a44bd58b3d198e2c8a22aca6914de29d4539913714cd112e006805e883b29ac5388a6714a229da1cec46f17a90dce1ce837285371adc5d4415d820e05720dfc29b037d0dd66048bf6865b0bd41ba42e387325b0a0e3c079038d09661cb82588533171c4b441ef8d8e07ba12fc25f142d000e233800284a30bfc50e424d8e56273a112c0350c8d087e3939600843703644d841ed88c6276a0e3c07b1aa102ae3498c1e80ab11ac225404194ea0e645314011838a2332006c0550082108c75d8011009600346938061003219e40558e731262247448a84dd0436364a02ac1c7001b00440068041084601542ff8ebb14620892008c011015601520e3c00d0c0606b2008c1c70e0a1d04006801100ea4392055c601001901560d6800d801a07b4c168d4a801b0934006873f00aa0a64006873f043e531c0f6816f01561c14171859504a10b8e006873f043e531c0f6816f0156) (ReplayFast.packedGroup 6 0x5c7db4085894616e4a0288510f5613ac27887970d5614940528689010908e6064819b11ea37420c1c19b0192374448980c91dca066c6e889b314022ab45f8897106f628b474980f70b463fdc7f18ff3062637a402281d70142128c11c818323025ccc8498ff50f5614244788243000a1224782423994760d6c11c95272a7d2ab60cd80c9136636e42d18ff6940300c4489c8f51ba50c4e236846108ce3fd47f88fef04e7135c2a99118819320b413985670e8a032493542738192050a0c1c03303ae168c7fb851123b503264168029004203d407e81051e6606040c18e451fd637a418984d71fe63fc4024891328ca05047498ff500f201c406482af147609cca8849138ace244a189c1051e66060472280fd1d2603d40108029105a3fd4065807500e23fcc2f8846d028214ec2af82738a1210ecba641d78292053c772816da5ee3a4a08cc8f51c89030e7f9807900ee17a40af8ee502da3fd40b28e9302d605140768e45148211b408c8ff10f7215040618df10bfe4cb47fb8499140104667fa8e9302321424288974d1fee12dc9d3411988da29047f18ee506263ea45568b9702320c2c7f290df04e6075a556c7af10ea340a189c0f7279a0c4cba24aab828e03dc66b811703fa1ebc6ce887523ee3fba372c6e51e152a86725840306512806288821a93ef1a5c4d849d18d820a7437449858fbe0dec72747818e561e0241cd1052df112f619089e484db275c54d40c184da030439c84bd0b7e181225ec4bd04da175c06087070e72241c076883914420594a3a898481231a6424386bf249e02445ae9468930b23d434c848b2f5e5e5ca8c958d005613a4500985707e222144098c76907312f407689d0818316fc41c860504da1a6424597af0182338c4fb979681831a6441c97af097a1814076826d0b522614060816b0e89280636f8b5c930b12f413697750e0a51d241cc4bd04da1a642cd85910e7e122cbd785bf13ee03048d285ad117a03bc41c8bf0897b12f42e48c3c897b16fc4c242e195b22d245948b0f07c22d02003c0070c0909b655586eb148e16fc5cc80ef0d3212f437186c1155a09a41368a0105c227acc4287489403572c550859108760094aa7426981de09a2136c6eb0d321b8c3608a470b7e2e640778aad14021c2425e8ba9016209b401295cb1542164421d4a018e8228043a14ba995561bac52385bf173203bc8728332955b2aac3758a470b7e2e640778699097a019c00f843b0b2243943a44aab948e16fc34c84bd0c0a1644555801f2c312aae37585bf0c0a166c2cc81bd148e2e6434c84bd0b2210ec012946887bb0f746884aa18e925fcc3024a99879e5d6a54bc6cb0eed1e4e2518792944714442be49efa19a06e4885956888ef288c4f74223802a1cb4997874305ce088cbfd82a108ed1b0e7ba95f91e6e457419445898b12026223bc6c31bfd09c65d4847704e128fe7a98e35030a3b524c5c6e9147e1b8a3ffc85b17f5150e1cc97c511ae233c46d87ef217a209c4c5453d8a8614f4788453fa0ba14fc784424b8786092c44c449d874257b43ff849c942f133c4259792839f126c0e7454f8a9e02624bec15d1ded1fce00a8bd48f5b541c1a997c705a6158c4748aa9104e58fa351c731142d196627987108caf0e643f9438d85e60e541e386a906a625f4554856310425eca18cc73105fe285a12bc3f10719073e3548689072e08ac12c82cf258e095c20486d9081a082423781550d4506d61d692d882630f8c392874b0e2e0bc41d18353152e50dc94e889f0eaa1d5c32b86592256158c47188e902621ff440388bf104e4e3418c97d52162081c0da81cf0a161eb4a024a9786a60e8c38b95070812195ca2c8822952b0e5c52e4a79af1e420452e4905a12e1df4482889894bb0684b18488595322214555839914ba233ca094a5d953222145558399063a2f145564885952e2a6418e8aad110a2a8cbcf88e1212e488c53c932f2bae0e4c54a94510dfd0f5627b87310b0e1384388856b064e20c218ec5e115322a5c52e83d51542221455181350e5a0c741f481ad03422dbc7634885a8ce2a64a2988850a1a2a5a63bc2871fd531b6397964a98d7192c15c4c69b0d22bba632c5fd18811fb634d87ec8f031e0499a4c5f873225ca628c44b0e89207e40f8ad2988317040034c3187261d8260fca81156657bc5644c11958a302699a8ada97fb28c41f84bf786f22fc20d2c135034919863308dd48ee30f943b8470b96562c7c56d8b1114ee1c2c5a14bf389022104a1a4bd58e621d1418f8a168cb7196c56d4bcfa0fe12bcbb08ace801b00346084935801a24d25e1c00d18a12ed6006969688ef003423b4ba9801a2ff25d2c00d17e52e760068bce82c300340b04b83801a2e0a43bc00d10ed2e4e006955e96df0034b704b6b801a5e12131c00d04c518d6006863496bb00346344b53801a45e25a5c00d2da905460068150954f00347414a55801a4c4a469c00d11a509d60068274949f0034a004a49801a39d251cc00d1cd928de0068d368e6b003439a426b801a09aa518c00d25892876006977c8a43003429044ed801a13b2494c00d125124f6006893c935700344d54a19801a55d250bc00d2819276e00697b6939f0034ba849c1801a5b1a4d8c00d22dd1c0e006870293530034b4d49a5801a4fea4c4c00d2c79260600690e692ef))) (q (q (ReplayFast.packedGroup 6 0x3fda044c0c31fea022400b811481b7036c3d941158a5629a2044ce9301f2547c3d287bb022a020c04481191ba5045600b8174820b0d5c1e08fe31fd60c5439f8ff881cf066c5f8406b80d63cca06dd1e50f7a036c23b40c38002005c0618a6c811b0234073953921be12642168fa880d7168c0354095808625bc04a85591fe255347f740fd864e1c42064c7bf02e9030e2f88ff2815305249c14095896e3fcc5df8fee80ff3fe42378ff2801306b4000c0011dca00240a2807f1fea054c74980fd0ba604fa03fc00900023b943008f6302aa053c7f18e9301fa01fc00486011ec60004772814f1d2603f40a2813e80ff16142ad8551126d002600480a91ec6025400480a91ec6005c03f8ff51fee000477285e91fe61e4c2ab8dd3018613240b1813f273e00a4a9e87b8818700240548f63002e3fdc7f98dd70f8e47b42f487931ba6038c9bf81188153032403fc0011dca05b40048ff700fe4dd479980a90002000c77240a9801215b4302407f8bd21e9c3e480a91ec637a403f40a980023b940af80091fee17a43d788751fe611b4aa88a2280ff005c0d34009801215b42ff8c40800704149664001800202a400180098bfa3fd2001c001015215b462040018bfe3fcc0008a41138e244a000c5e900023fdc3008ff501863a4c00180091fde3fcc79981151fe201fc28485d303062bd40e48dd3010602943ca88711325072628484b12b21060e24c84a3113a374a03fc46d029a3ccc07d812d297a37c403f84a3122501fe236857d10de479441e84c9273e5b246e9807f014904562f480011fee18047fa80c31d26000c0048fef1fe611b479980fb025a04540c194bd1be2135cab696c91ba601fcaa3418388e6105c7fa846d1e6617a428485d32a9a53ec22984991c8a37c42648b68822b17a40008ff70c023fd40618e93000600247f78ff31e661e448f685d3030500267f9846d029a3ccc07d812d0a1e47fca5e857d0012104c6f8886f1fe255b48f28dd3138e54aa001cff308da0534799853b0a823fc408a8dd3138e020c25180a50f221e648f68857030613ac2788fef0992143c4bf80030822577c7fc41158a823fc4799812d01da55b47228a411be2045424c849f0fa23fba08ac5411fe214ec236814d02ca01145b484c922323fbc287811513ba3fe43098fa9039208441028fe31f860cbc88241c9808a053401b846d23b5045603d81fd08a610446bb40c39fee04540008f331fee051c07d8ff30bd2045c3d287ab23da1e5c3008ff508da157c29d85411fe2060c7f7849f130e374c076956d1482030c5554183a9e244647228a410992544a000cff303fe072472285ff1fee00040c18e92800317542ff8ff7039239140ff80011fde3fcc2f493bb1fea62646e984a304363fc42e991188307051c07b8182839307fc7f985e901d223d4acc8dd30992569c4e38e93028e03dc4d68ff108c2072425184eb218a045a0ffc5092bc63a4c2ff8ff7022b1444064c6011fe90006211811500025d3430188f08003045474980f7028e3fcc2f48239019223d46e98001039317fc7fb40c99fe60454749814701ee08e40648467006e01142f48a4109d65854429885103fa1ea44178b97086210ac18581c900123ea49f681fe84731324acc8e450bfe3fdc0c1c18303ff374c06190d283074eccabf41158846578c2ff86012521032624c84a1265a374a054cf63012a3d8c00b81711ec605247fb8ff31bae1f1c3dd85e91e661e4c6e9897b1c8a17549cf40959e6601ae7fb8db900d6032400b8a6d012a3a4c2c89622812b01ac04a926d1dca005c0eb8ff701520012064cff71fea17b400b819b0c0a29b204ac30b0192025477293db00d6025477290eb1d263fdc00b8ff50a2240542708a68812b3fac03590eb1d263fdc00b80f7012a22d46ae853b068a2a6cc298fc313be05bc7fa88ff0bda40ac7f88fef28f2430a04ace93029e3fdc00b8094819301ac18590eb1d26053c7fb8017019202563d887c70129032600b830b00d649b477283bf21d63a4c1a88ff71ad2359445a8d5d0e56032428585112eba3fd4411816f0812186414940c980d6005c8758e9324da3b940a78ff7278602a63d387c9012b375c7f9406b812a01ac0cd830b17e23034a51985e812b01ac00b819b17e2297c95e85e11fc629848ae8ee506821cb42eb862b1f861d0c60c8aa7018a021e3248a72810b2ac456288c3155d005e0cd80c91366168c0d082391ba6060c0cd80c9136637445008ee51fe60c4c6f4804512e2075c7fb84a3012a3a4c00b91812c2a1eac264800524a20c2c54d401781923b940eb819b136625c46e880451bd2060c0d082391fee025474980f71ba60d447f98313030e35a46b283151ff2005c1c98409104a0214288873f1fe9005e0648971033637440c183151dca075c4d980451bd2068411c80951d2603dc6e98ff309460c4c6b48d651fca005c04387ab280902566e98ff309462804189809501fe5474b1188a502fa3f9427c8fa9048e02a40ff93791f8502a63c4909310f2093c1d285ba802f0c547fc8fe51d2603dc6e98d691aca142400b81150f561224043c797107602a427584f1014a092435580871449122624c84a11f6e3fba18ac20b040a12247d440179fca07f474983151f52005c7fc82050913084c7e140179fca3a4c18a8fa90616142439f974d288e) (ReplayFast.packedGroup 6 0x6c9978018803b08c413c827f055209c200cc01b003e25340308019003a019447b90d103b21214176824e8037013c00d801921aa23cc026804b01a9013e027806300c2168ca7f804b009a12ea027c01f129a5ad44a281a5121e0144027806500ce2d7c3af89392a0a19ac15f890b286212fc77a8885079224fa0d2c8f3003e2534025804d0166319c0d289450b465ad20d2c01f129a06941d785a3279d0696030806303521b44025804d00ca06aa00fc06300c2006c00c804b009a01940d98955003e251447981a907a65e3c470877d27a6240c0d28c6702fa4aa40d5c8f705da0b3c0e841a583660fb400f89450366255447983d32f1e23843be93d312060144027804d00ca019c17f81ab0b521c4448586a30e5e24b449f8655034906ae00f89450366255447983d32f1e23843be93d31206018403181a900960134032962111ee0bb41678d1881e7476c249401f803e02ce03180610351007e4798051096e007c025804d0166319c1df81b3035606cc4aa85af22a224e2059c01f0366168c0d5401f8366255407985d50ba6168c48e892d097224fc8cd84470366255435a806100a2006400f88e51096030405989150902133451386050b2210da25cc051139103ce02884b701e612e42e9892c8973111c2ea891c81e70144025804d01e512de4e4893e8367175c2f0892d00c601840d989311f1624fc02888f30342178c7c3891c89631ad425344a58d225ca4a054489a0c61b24948947d22322eba23bc6ab2e1d088e368872d13b218ac3bb8589013230641118bf088e71cb43a04431821612e40be428f817e0a3a216c2c5151d109e166888487ab121c1ea442594061c4202bc63900ad105e2738a1a87ab1a8433f436f823a218a1adc68709ce193445b43458ade418a15eccc105790cbe35e8980862b1adcbe5431386ca5d2436442bd95da0a4e1d1839915610a3e8b988b90d56120426f84ce850b1ad405f8a1684b31a4435a874b0b6a485c46b88cf11b22104425907f0efe42d4918916525721da4436828f0dee229a11cc45927c61d02112d4a509a907fe2ff8c6483af205c4729384839f1a2411583970c9e09620e4cdab1c3e129208ac1a10229060eb77887f2cfe22120baca1308960a120b9ca632bba297a0b6cbab1efd054e27387e0827f330c1f44137878a00ea08cc8eb0ebd039e27b8bfe811f023c5368b2101ce2b941e2811515762b443959335100a1b745d98b14822b039caeb93331512023c5368ae5078a2c84568813505ea1cac9118815236e201c43288e906960d444be8115166a456c8a68b311b7e2cba08ac72d0c5615b460c8547091e1962073c0e7022a2aea073c08f14da2c8407391e9166a08ec56883cb267e2a2499a95ef100e2cc447186971b7e2624439411590d60eb4082c5a30ec5039e55180e710d62a7c2a483f081cf4cfc5448ad115760bc41a9849d165903261738000811f03242e280c923c21d8c3af86971662023c94087d107a9032607386a305de47cc57b84ff0e622c5499f895315a22a240648abb06a6224c59640e7a3e62bdc58a85e1166a2b940738485265e1a9a073cae50d460bbc57b873114da2cd41e981ad072600543a0874517aa18dc55d83b301ce4d2c44c81711546177c2748cf3089636ba073c817240e438459640db86a25772064ca8926660e844a98aba818727cc4a940a990362b4204acb4d0f160dba046c2a710ed02261d6930a80ff161c04c407ba3461d52035c69f263e16843af405d8d520f1c0e7913c80ab11d42fe8426808f03dcb994039802a430200bc413006e0124105805d106a10b427382248013011c9314001800200247b1400180d60224284808d02a63b9407d804501863fd40b7807b1bd2075c00b80010e7e3fe403f8039179614ec09c87b7007e3ea410e8dcb2746391201cc07b011a030c7fa873f1ff2005c23c803908ea3fcc7f78ff1000229b447a8a731c8a1ee4273957300aa1e7a046c0c31fea023477280e7002a4b6a046cfe300f637a40618ff503ae066c022809508ba11e423e84751fe63fbc7fc8ff1006e08446a9841300ba1e7c5f8883519e2023472240959bd23f8c022807b022a030c7fa81d7002e00044948e93006629b447a8e451fe602540549355057a1edc1ad84e323010256019807b022a022428481d706a60d5cb2780950f5501ee044850901863fd40008dd3019205a497b8ee500f63f8c08280db0b3904160618ff508ba11f47f98cdf1ff101ee0618ff501924bdc7728dd3027e01ec22e847d08ea3fcc7fc9535041608147d489ef1f85032608c8dd3010605c40618ff503ae005c74980f902a63b94064813f08ba11d47f98ff112da54d43ca87910f6a47b43dd81372a2e05cc0828e44827f030c7fa80890a12000406d8bca8193054c7728e9301f204647f78dd3010600c46f4808903ae005c7f1813f2a8a1094064804501f21ea43da878930e60d5409b413f8f2a04fc3da80a882a7030c4168ff48233374c044850901863fd400084790232546c772411981f6030c7fa8479022a37a4044850903ae005c00080db179625d47f18e93023204dc09f95450932337209fc7950f520d4cc39411981f6020c3d987bd02e9036e07d80c31fea075c00b853b002a04e406d8fe4822b022400b80011fee29b42d885b314ca495453a4089802e000453680891b72)) (q (ReplayFast.packedGroup 6 0x21c53b83c72fa20ecc8db88e9090a5e3c53941d383a61fc453941d3810e29dc35481d3046200740378a5f03ae18443b788e3100e29841f6922b2fa9075e1298a6d010e29dc354801d14c601bc52f82c10c220e540eb876f10fe2384b86909714ca2d3c4d2865f08ee299a0e9c01d0d4a1b1c53886cd14ce1b04539808714ee094c53687210ed2238484b88e3100e239443f884b09ca01bc52f8a6305e629841ec8395169e5f54ae986672e461884266401d856a296c1d7806f14de007453986c113ee0b6caed93d11b0e20e200ec06f14be1c6c15a8a5b075e29841a9808714ee5e8c178869f0d06456c47288e3240e201c3b28ce103c2074c00e81c50c2e18dc31c8a710d8e3bd20e9c2b514b60ebc530806f14be0bc41a9808714ee5e8c8ad88e3100e33840f088e510fe1a0c1298a6d0d521a7c11d968903a61c24533942f09ca5e2453842b5847601bc52f808714ee0e84537871b03962984af7938d14e61fe434b907f22b21ad44c48a6684a7170412d8a5b00de297c0438a772d6a20a4539406f80de575c52d41d3810e29dc35486cd134a582c53282c12e1901be0e994450486074c0378a65010e29dc539849b036a298a0e9ca6d0486021c53b806f14ca074c53986a9059e5c34458907f22b629820e9c08714ee29840e9944b14c608ac40d8dbf0d5e29c20e9c393090901be52d869d0b8e148c0438a772592298c0e7849b14c90106037804114b60e94129406f80de2994348875114be0ad4c2e40418ea2074c0208253913e29ba0e9c06f14ca5b1453482ff14de271453685d509f2299c38881d30e5e29c20e9d2a9077e29bc1d596210a6a18e43b98a7280df021c53b875105c629b42188a6f0e26227c94e8393056a010452d86a1046a01bc533848712ae28c47a78a73110a094c538406f85fe5884537868b0e2616bc0438a7700de29a4a1181c503a6174c8b5817914d60944016872324421c1c47288e3240e219430d84230a1e2254220911280df0bfc537806f038a075415f893d14d50afe350808714ee488447292070c36108c67c80af09f214c42c7859300f901be11a90d700de42bca2a80ef04420afc2c792728a6b0bfc0438a77229a29444728a6b240e24f4afa81c528450b8e1718431a55a29ba171c43114e6021c53b85b314d2122c8a0817105c6298c50e8a6f010e1d44389889f253a0ad4b2e8a5a886317a40438a772f064f4c5348a5f228205c41718a63023a29bc389929d14b624f423585e6844b1cc4218813c836345040bd90bb003105ce0d58772810f178c043413f859a0002043c13f0b5e05cc3968087044a13e48a081b114e601fc3a287050a6506c635e86992426154451c413f8bc229ac04382250c6e299c09f8a750bae29b453792ad11ae46cc43f88c519fa29c44838a72810f299404381b0886313dc8ce870509c1021e39682250c6e05cc09f8a75010e15b43a285d709f229b438285b50a6a108cb8c8a6e810f299c112813f14ea10c434886370b6a212446f808714e108965338173027e29d4396822514ca4c6c3a08a6d0ada47343898a6e844b06c439681730a761d0404c8863228229cc08586bd0ed61a643eb41738862089453985e114d629a409f8a75181605ca112c1b1044a10c62eb8a6c844b29a42b7813f14ea16cc53792ad2512235453288650d3208945338a9d11ba29c209fc13f14e61a5c2a791bf0861153e09f8523ad6a29ca218ca690bae29b453785c714ca17842f18a6b10be299a112c95701220894464413f8bae04fc53641b18bc229aa0b9c5e314cd04fe368813f0a9e10c4ad4888506a20b3400082e7267e575c0b9413f8e5a17a4368871105de04fc33586cb0ec222141c98c19059a18ac000835105ce06c499f8a62827f1cb436887770a4604fc44283e9059a4cfc06445238e5a088c2f48a690a461a7473f8a650f1e29bc214904a8a471cb438887770ec20ddc18f83e908e701ac1d9413f8e5a10c438886cb0446112c53091e914c62a5c2f481ad0a1201fc8f084731cfe18dc38286db22da14d43b0831f2a520ecc09f830929fa55541218522886329848f48a630a9e11cc31b84310db717a434f869d14b639fc16792232e7e1b6a218c59f0ebd006600c8430884b0064212431380320c4a3c5c0191315025600c80948f0700644e8477380321e6a38cc0190e311bf600c8b8c8b1700642c5410f8032043a37bc01914690ba600c82e88dbb006437e46a780321e0a1b2c01906c90a7600c829c837b00640de42d780320b5a32cc0191865193e00c9604891b0064246464d803228da30cc01914b108fe00c823e8c2700645104251803209422f6c019169916ee00c91428b730064508455b8032283a2acc019140d154600c88688a7f0064a85428180320a0229ec01913fd149600c89fc89ab00644fd44bf8032460a25dc01913e112e600c89ec896f00644f54493803227a221bc01913cd0f2600c88ae835f00640d742ed8032278a15fc01921e900b600c802c80fb006403e41ab81861a6435e876b06f206aa13fc7730e2109c600c89f28187006439680c2836715dc0d185f68357122c33f41a59b923dfa059c4ed0669019e35e867e80cb1aa465e40638d065e22030d0b90ed1014629e853e809f3f3c1a08ffe809b40e4265903280972394b9a401f8d8231aa00dc3df22c90066059801f129a) (q (ReplayFast.packedGroup 6 0x1aa40eb8ab92f96239434482cf04520d5c24386c51569075e16781cd0c6e075c00e83d3072a4534474882707820a5c39882d30342103c1a88742852f2c3c14b8351081e17647e343c1803a0f4c1ca914d11d2209c0e68637059e0e942048351052d0e5600e81d7039a18dc1e0845107e60e541d2841f0bb22cba20fc3d314f10fce0e686370782114400e83d3059e1aa4169978f11ca23a443f88272e1a2974bda8afa87830fcc0eb83c115bd0fce0e6863703ae00741e986a9094e0e5c115939d072a297416943c183ae2b2caf7831915690e56587845116810d5e950910d05f5075e00e92a111ca21fc167868908ee073431b824303ae0b4c14b835119de174c17e42d38ef2023a14bc7310e85075e3bc8ad0839b1a241678cfb116241fc8ad81cd07a629820e6c689059e33ec14b88b081b7023c59940c981c633da04ac4b7188212e2045c5e9034206b47ba406b839a2cac03585d7164101ae0358b29159e2b8c1cc808b164e0734595876b0bc62c8c582801d07d21c4c345978d03422a1c08d89a915e9022e03581cd15c62ca41cc809501162b3a035c1cd16562b8c39685d71642075c04c874506a20324365801d159e59f40358a8681931b4444282cd01b603220ebcae3164e075c169888483af2c9cb5a81cd1656121439687f10766123c2cf8710839b2b8c0e68a870456073c593849b1b7e121459283930d5e206c56741cd839e2c9c571849b03ae1afc1e38dbf090a2e7caeb8b2507262bd49138ab90e4245345918a19039a2394346871b110a481ca43932309f9073e3548ae306ae073c1ed8b29150e34bc56743578d522b8c55c805d05e60f1c1ca87ad159d0d1e1e3822b072e5a7a0ebc1d7078e1a5caeb8dbf2d6a2a1c6188b250c1211ac11583f31609075e1b387671572075c442848509d20eca0ebc1d716550b4e1698ab9072a2b3c1a987331b7e2c92169c6972bae2a1c61882c5159e120c46e8b24845f02fc16686ab09ca11dc45887eb108a4454b2840dbabae036c55c41eb92be16ea06dc099267e18ac06d8ae2812b233c1a3408b87820bd45948b2b100642f48d492dd2342488c18e808b0cc608bc39682d3012a236c0f58827164a102c394834b02fe021a04ac68527a6503c32b8ab90b5e2c4c27c809510c50d1e44f8b2285a70d4404c862a83d7235c43f92070e5a2ca43428099124e24ac0f5835106a60d5c1ac8b230e261d1c31b86d70daa36dc30b82d308ce1f4a0f5c61d11b6209c46b887f05062ca434289271256102420582d105a60d1c0f081eb0c661f7431b8b230daa36dc00e8467033a1e1a1a3d577068d0f6e29c92a9077e107c47283da84a345ac128441f90fe481c29c8b230d064aa41df86a9159e15a402e8b212c3e2ca438996d9083e1d4c36b95f50c2a0b040e2849f21ae2bd220fcb232c4218dc31c8b250d8e1cbc0f8863112a6043420f817b005915a629c92a90ece0fc224dcb2909362b8a29ccae3039e2ca424dcacf133e2c8a0e7cae3039e0174590446b8b8e2bd20e7d61f150e126c57a869d0b9a073a20bc38d28de23821c6d15b159d01763b3846b061a239443f805d15ea1a1c273967f110a087e2d2821e80bb11ac18688e9104e238484b88e510fe1f9400e892b082e2b8c02e8a87159e0e34aea8ab8882f11ac20b8569150d105e235841715ea1a7418688e9104e007456783e30a72518220bc30d11ca21fc35484168a730e4c52e40ab87be02aa235cb290a722bd4342801d0ece17a41e9978f11c2179c3be940b27a62c4c55c914102e22c8c37d871315c64a742358a86843f2cac354801d043e239c3bf88e510fe2c940d0861b150e1a7c36c85af2a0a1d9455c83930dfe2b3a36cc153237a2bd427289a51609186ea2e8b228b4b169411d8b2b061a239443f85e90d52179c45d8c2f15ea1a7c2738a1b150d16965958acf061a238484b801d15c60bd41c6811315721694543430d8d520c3229cc01d124e24ac5e785338b6a139c34386a9110222c446785f30bf21b6436a927908e2055c070820f268513f616d82312da113769a094bf000d11ee35b83cf164e2a3c5608b3916ca5f2a157c4fd060e1c420f7c533132214e20a1c6fd00f21b72065c5e30bae06b400e86cb0bae178426e8ae90e5a1ddc06588110c920a8437540cb893200ec30d81ef028605048ae802100e23d04065887c83df07bc24c8ddd1b5e4e7c15785a30faa11ec77a461b80763e3226ecd4109ba14ec30e872d16de08e430d84471e12175c53681351839186e2eb8c4889bb14ec39685e916de13745ba861b28bd137626e853b0c3a2dbc11c8f0f20b2111c30d46db81aa0072356c4dd118242dc2f9408d8d2e0234374461b96ea04d460b4611a8fa4b6c4db85328b271b4416780c88ad30ebc85345518b224d0214cc5c70b221b248a08c210531153e1f785691efd14d62c89264814321fc4208687095a1b6405082c12641148e4369230890f0f3c356447387ce14f2218c9d91f190b8e6328604857f1b0424291e908e50ad61cc890485370f1454a42538d7a1fb20e9c46d08e2415a037c64900831cbc98c401d803a29d40438a770082233c83f979f14c1007600e888500de297c0438a7703a6298c0ebc2f3072a0a6a0e9c1d3267e296a0e9c08714ee007444286b700de297c1d082c52a0e298200ec1d314b60074531806f14be) (ReplayFast.packedGroup 6 0x15b42c3810900c22c845369221283a0a144728b2f071b2d8c44240618b6a018437791cc82131d2c24086ab0d0e2cd40f18b2b0d5a0f048e685f311be2d0c22086f1110e18dc397928d1122212c43f81088493091403f809301420d3c1c681e3166a1aac34383c108820ec4595873109ee2fa41f989530492235cb8d875884931cc4343887f04921b521f9c1e30d0e2b1441888a9196e2fcc46b43c189021aac26688470efa0f021d8cb35088e2d0c1d888d70783271459e43b18e5e1aac343887f0daa0e5631b8740871b091428480a109021aac1a7838d24425074472884b10fe13343a984410c6e0e545368b2f050a1cbc9468884872b1a1c39180652442239443f8753041e1204355884b099e035c26684430092210452988e10efa16d403089c512f215dc217438d848a0e54495892716420e3483f8532872b09140508481069e126407385af0e621aac1ca884b10fe13343a98441049318dc124439591ae23944ad40e78e62039c3644245869e0284049807f093209141ca86c9072e2ca439880e7a5ee039a1cbc53b0bcd0e5603f85870bcd09165a485af01b61d3424086ab1b2e168c7a08ad922b62394473884b048a1dfc8eb84ce86bb0c8c4314345a2e6221203fc34500fe1cb405084810d560d3c34385e10e8218dcb1c88b1108a133c05c872d0e821d1427c8705003a2dbc36485a31d550d160498499068a07fc2e8434581260d3c24c835d163a175c06d899506890d762eb80a1069e0d7458a85b506890d7689b85b7068a2cb21adc11515090c762f0806a852f175c59e4249aeda08be27f844b0ad5024e11780930ebd091624086ab0d0e2104425887f112212b4918824508ed08be2e0875101b609242d780a109021aac1a78687045e0a5c08a81b502a62394420884b0a4612b214bc75101b616bc14b884106390a5e2d7868709520a5c59e431d910e46f400e42978852171458f422f81421a1c3a880db045e0072124c751069e276418e82488213422c44240938ea20d3c049810913b23194124c0db06b610c2084c0930eba1a7c33580a109021aac1a786870932366c6cb901f02120b3cbb180011166587484282491bc904263558a93036a2394425887f099a5c2c220835c81270a5c04989d90b121812049c2970d3e19ac1a786870932024c9ad8109059e2a4c0da87d511ca1f4443f970b06bb18dcab48ba682131b4434f834f052e024cb078ff28127126430285910b365a0c00e87d522fa57fc049810904c10d6e0d0801c852f06b43a880db0ec6088c35d80150bcd088e4ec835b0ec5028614b8b0f01422c444ec82230ec6175c583835b98321aea18ec5891881088e14b8b0f01422c44368822305060b3400082e70bae575c99f8b07156a0d6c56f4223852e2c3c0508b1113b20d3c18e86cb003a088c22585a31b5d028614b8b0f069e1a1c3548115036a2a0c47288e30d3e21fc403967f0daa221431b835d16161b1c6988ef5159611fc0f097d5156a54141d885af01410d761a78687036a239443f97891611068e1ae81a308150d1600e81ad28d50a5e3a8834f09320e5429d82970bae026458385b5072e17441a28b02872f0a5c2eb8b070b6a00741ca853b01321cb41a784890b4618ac5b78daf02d655047554297872a2c44bb088e511c2481c3be96c516060a5c3438b11069e1c8c0328b070b6a2ec4202888a872b246c48b8b050ba617845838b11003a14cc83f932b15950d3e24c8e6709be0d3c1abc5d71621095612a93d2869f0d3c26f84991cce175c588849909be2c3c733811504b62a0a1a7c4df0932399c12a96c5160606d44729207052f4f4c55a84f90b7a2b2c2c8929108460a5c56f82d3933e2c2214bc95316121cbc389959b16150956467907f0369087e578911f15f5075e587911f168107369508aca836b456c354801d07a64a84be58acf0bbe2b2a08ac01d03ae1aa41e98115104241fc262411587a6075c08a81b516520e944b2944f0e262c8a0dac3d30e460954af781cd074a0a5c20f81b4839b0f4c35497cb11c2425c12a9223026a57bc47387c311c621944038689059e1c8c0328115039a18dc3b38ac315da04741698393256205c433d8403069a158c0f087010a9a4d7410f8b6d161d0b4e08a82552bde2b0c1e986a92f96238484b922315da073431b82cf08120d4459d863916821cbc3a389530ada13cc5254255822a073456c83d30d525f2c470877d11ca46cc3f28689059e1c8c032846f074a4f4c44f840d081209540ce819f04220d7c40688550c8a460214bc3a508bd087e204834d074a18845a041b587a61aa4be588e50fca073434482cf0e46019423783a5289e103420482550de61bd40ce819f042206d44849106836b5f2c47188070e46292c1a791da822b0f4c0eb81cd0c6e0b3c12186a90da21d9c08a841f081a1024047819b06a24a143a180010e921c2438f859125b644ac4729207036a0a5c60f888d2bde207a0dac591036a0fb43218d0d1d2a136a08ac2430b260e5c1d08297023a0e4c3a883d303ae073431b82430d521d9c1699491011211540b888e70f8606d406d8115043e19ec56a863915a50b4e39786c70e223bd483b89db0672149c3a0429787a6075c0e686370d522ae455e87232f9618e44718abf100e21943978297110a1b1c9468aaf1dea110409a81e10a9a1c048c9429787a6))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c08f833480b301649d841bb83760994bd84173996a16dc64c415b8c023482088c5ff00ad036e038958a8153051c019804508c655aa050c02929f5023e38483271295015e02b85e1010d015e043805701422cc404780a90772036c088888481b7036c02b8ae515a257ac59640a9811e015c0548bc1151229b457280a1166206b41e29011059e164c00082a70d8502a605485e3010d02a60508b3114da003c5838af701422cc4355808700ae2b9406d84c7135222142a180bf059a1bd4125408780ae2b940508b3101b62cd40438ad107b2131c554408795a22cb40508b31166a015c57297c711c21df447188e50e4a0bd40b886a901b61d2c3038713113e4ab445f836b0b5e13ccbca907480f7015c5728087110a2aec17980db0e2e023c60380a116621a141e1807a810f02a454480a11662021c088c9a915ee178c007408781b62aec38b8057011e301c5728087166902a602b8ae51576036c38b808f180e02845988685045600748d68ad0810f5e1c568405781b62b4402b8a89015204445908a6d010e2aec38692f2810f2b440888a6d0152015c54480db01422cc4342808f010e2cd4396809912a60bf445582cf0796235c46d887f104e10241a887470c6e585c23988848223036c0888b150e2a02a456880a1166200744de96bc82231cc405480571512036c27b895315760444a7a842319ce2cb2088c0db00ae02a439884f712a62aec0478bbd127a0bbc56880a116621a1408883b48153015c544808f0b5e02a4398815b09ee24f42c384e1055e254c177811124c22aec5de874706362cb20adc0a90e620284598805715a2023c06d8b150e2a13fc2f0801d12a62cd45de872507c6513a054c0a1166202a40078af70b5e056c8ae89b72151056e0508b3101522c1c35580db02e62c5438a8087166a028459880990e5a2b445368b21026a015c544808f01b60bf416783cb28da056ca168637077a0d44a0d895282e7028459880a9001e2bdc0d8808710c61cb459a415b9de2459c76e40a9810e178c59a408780ae2a2405081151661015e0508b3101b6021c59a80a92552015a054c087166a028459880db00ae021c59a80a116621aa45688725077e44ac470877d11ca21fc90380db0d0a2cb438992ad07e202a459794e72f12566c36b8617093e0b040e290d715ed02a6b1082ff01b61cbc36381f1021a19344319588810f2b440508b3101b61cb404383bf07ce2214bab8abb2c42028e2d48952810f2b449548abb06a6036c9548abb0e2e08d456880a116622e041d193d3110a235446d86cb0ffa201c413938d010e071499a83cb164210242f282c1001e0aec15b8af711ea38e446640a194da036c0518ae5078a02a459a80a1151212c458385df16420e7c8cd40a194da02a459a80a315ca0f1406d84c7014222141188b53160e28bc8b240a9814222142748a6d01462b9406d84c7011e2a241dc85e116422b4409a92eb102a201c99a897d1575028e05185e301462cb4047896905fa29b406d8b35113e233c2ef907f23362c82051cb070142221405183e70ed5028e536808f01b62cd41e9916511c21df405182fd1335028e050888504762dac3608a6d01b61a6c2dd80a8814329b40508b3501b6028c054cabb02622b42051cb2d01b629b40508b3501462b9417f86a31642466c470877d0506023c44f839328ae0bf2050c0a315ca29b41e780db0e962b4459680a10c0e1a2c05481ab02e62bdc54482290cd2178c58340a981b62cb4389860701462b94568872d0ed61af4536874b15760d4c178849d15121fb42f085ab0b422c84176878106ee13d44318b148147028c1b38283247d028e11680db07322cd435b80a8814307840f38811165d018616b82310d4209f413c80af03aa01f202bc2551575003e0078093003a028c0308057163a247c49180a1095e2b32050c53b20fe14cc2e98b1480af028c2e9815b014201840498481069e12640e78b3b01b62d044ca8056839f16dc38a9137166e1c844e9415b80c2028c398801d012602841a784810d560a1444286c7074e235c47296c521922b62030c09300fe003c03080a08147028c00e4109817e2212051c0a100fe003c0498481069e018414288850212028c5944109869e0284049807f001e018424086ab061a2394470884b10fe1df426687532d8a110431b8b91141101865a48b1f226e2cf2007c0610b7a01fc00780610b22028400e84f90d924a442e992f722322cac147888502122d0c3978b910e0a5dd2084c4471e1204d456d40e792a60fb2007c00f093201842c885bd01cd003e04980a1069e003c5949221283a23945a0887f0e5e0e9c363834481471204910941d050a23941c68b40801f028403085910bd2142424086ab069e1a1c084871f0e5e45ec032802f11ca238c420884b10fe201c26684cf0ea6012406b8465041e16f494880a30846476c0f684ab02b202040e780a10d560d3ca0e844515aa0b341e68563069a0be417b800e81471a1c1a780a100c2042438f806509021aac8bd88e51096133c43f8753099a2104474872f005e16442de86c92522044421184ab0102083c06b80a1069e073ca0e8ad5022a0b34051886d0f2a04d49eb8359033a056a0e7cb250c722c8a084c109039e13e44a98417157104262c8922111ca21fc1ca875280c301fc04980a109021aac1a782450492) (ReplayFast.packedGroup 6 0x10440018ef703161e7c3ce882f23ca01a401b856f14d902960018ef7031603eca89879f0f6a5734a80820f0402406481390f31f9d01560108f37002e009c07480ed0482376472880750026000c77b860102b625d4284852b202e1f549d584c9099625fc80c84112a7900860108027ab4e005a010c0170b464094af1801300ea034407880e901da00047288dd90062128cab1850900063bdc02290230bd60534236821b2032471422b845309920154b0a4013802e008400980272bc64a042ff81ad002d009e79b8021202e004c811846900063bdc0a6853b002e02942f485ff204a143c2be802710de37648f28036814b3cdc00b8165014a1424398891881930ac437640a58042405c0018ef701f6004c8118469029a14ec052857e8027008480b85532032104c0a7883f0aaa161428480031dee2e9452483231f623ffc0a58209002e000c77b804529aa407c0098dd88043005c0108601002e0084296847902ca04e2010c0031dee408c0a6853b002e01140138dd90062032401085e9203e11b406f84b30afa0374437987d23ca000401b82071e6e22947d8402180ae17ac297802081931424010c017106600a40108103297e1cc421240a5802e000c77b818b29ae03a47284037810617fc80f90250946037c0524027802e03b42e994d6802f005c01b852b20fa009a02ac20f0402409c3168fce806f40947ba8055004f015c00b850900063bdc7ba8149008a17a40f68c65204a009c6ec86050a5a405c3ea901f08ce384ca8a87c910a2069c27584f102fe0ca426482d101c63cda013d01f204a005c302852d202e127c2c2858f02d23dd40f685e90a12000c77b8149008a009c208841320321754229402788ce10ac6bb882b03fa214403e84f101de0b440004017802e0b8c00b907d00ad005e7ba80170bfa407c8128027202e3a544d58f3700063bdc0bf8149008a1ce4397873d204e00bc06e80c8804f053c00b901f0bfa409424f8467006e108c7ba81ed0bd205a40018ef7029201140928e95135600a40138f370e7204b40bf902707f240643e7820f040a132c07a40e3a4a63f9200bc0571eea005c81280558bde407a00bcf7503da05a40018ef7029254cc02a8f372032053c2ce897508ba11f480b901f204e00dc00b8fb101f23ffc108840707fa038ca9a8fe520220d046ec826905423f3a0a7c555135504e649089aa825b1cbcbb840f9924a4faa027c0031dee1cfc879804e81eb39447f282a31f9d028688c90c3250651e45b6405390ce5862001c82d0006014c02ccdd901be407a029c00311ea00fe72880d9203d000e811803f1bb24bdc029812d204a3a7428880031e6e3a7407c844b1ffe056402c90190092118c9f8820d04123f944cb8fb080b3000c79b80f900a603b42258fff02b2057cab681270ac24fc40fe821113ba409a01fc44b1ffe408c0ac80031e6e014c0af80a120321594093958128fa03d474e901f027201642509017007e03749f8413980623ffc81181590a125a9401f94f101ba553472887850932570a050c0031e6e020c018844b1ffe408c0ac804908c6028431e91810f2a1eac05284990272142497b8e9d2d4a0974b278fb1061610f209cc44b1ffe408c0ac84630062012405091810f56000c79b93b125ee3a72050c0031e6e020c22592f701ba028480f40038006014a096c0ed1331028680b96a51ad9014e029882d20f9014e0969465029e40640968f7503da3ffc0aa80a12046049c0ab84d729e24e7ca3e90172d4a407c6ec813900a619920abc0a12046049c7ba812d03da1584a3e813881433dd47ff8155029e406409681ed27b63cdc05081a70f8e47b40ab8e5126fe13249db415788ea53ec01490fc81434f6c79b8475025a3dd40c090fd014239420a7c82d025a51f481184631eea012409681ed28ca04e203dc07b204903767ff820901b904e68118e9d027214448128107066a01ea09ccf7500663ffc2038fe502ae476c7ff820304123f3c7d881b92202250a06ec0dd1f6104b622585570ace1d1203dcc4100f5049e236901e81c703ec022817f01c634e206ecfff040608341088fcf1fca409c1358029039d00fe024856129e2406201ac03f025a00d201fd01f08de1cfc81340359dee3a7401f81270aa6406429d803508f217f439f9027041610ec015841101ba03440f6858b309e3dd206ec147008a1dec41b844d0c3a1884a3f8fce807f3bdc74e8479204a03747ba81ed024e154c80c853b028e03dc0228351006a11e46be8d79107e1cfc17790270876082c01f8411008e1dec5ec87b70a16145c41b8139089a061c30f86212ba10376812814701ee01140b781c50c020f2400094d30ec6081c6ec8277049e037484993f10b6e16c45e9412d88f2058c9ed85571e6e056c7ba81ed25ee3a740a7812d0e7a293a096ce9d006a07147ff8fd10676082412e89012595049e01a81c508f2056c7ba81ed025a01140a481f1203e25d40b485e90bfa40941148f3701fe23bc0938fff284a08243a1956517e23a0419442298292011401a817f0f2655946ec81fd040e01f40778fe483e33a7480f847902b63dd40a48045006a07b40f88bcb0e7e17f4813841b0e7a4094105803f019210ec38887ab030e05fc00290111e6e0c2c1c28dfa83e33a740e28fff1fa24f3451441ed81c6407a0eac3030665073e6c1951904d6)) (q (ReplayFast.packedGroup 6 0x45447288e114f6212c84b974b15622abc8d48be7234222140b886671a6239bc2668abf088e2ae2013c02700a22ae405d85d300f61cc42e19141127a161c09384fb0612006205dc05115722ad407c8ac51566174c02b8abd0b6a271446b88cf11b2212c83f877f25720072042c5d300ad014607c8397004e030455a8ab30d22009c0428ab701f22b1455a922111ca46cc42584810b7a13e429d86b50e9a23f42c88cc50a621b2455f845b084620c400e8a51283a111cb20911f00a2105405d86371b5213447848205036e02f4099408581f22b143a8871501822accb9796de804f03e45628ac1156a003c55980850ba62ae491088e52366481c2df8685004e13e48a080e30b2214c455e86c908465d9c30a80ff24c231b455f402781f22b145608ab5001e2acc04285d315721c8c34286b5156e1c54376829301f22b142e98ab90d6a1a143918ab70e2a1bb41c992210b7e238c43282ed003a05c40138abf1a2a2aba013c0f9158a0074013868511fa187455784f52442239c3e188e310ca201c472887f0e461ad4525813526ba1f142b9857103320194b85840701c202fc10787da810b2b040078ab3156a03e45628057010a2af4b928713157e1cbc0938117156d049e0d88862824b03e45628715022f16cc6e089d2810b2ad45608057001e2acc55881171a7a2af45588ab501f22b140078ab30d0a5c9455f90e9110a5e64470877d28162adc8a081710109045e07c8ac50d0a1ad44b98885022e2afc8748a7b1a5e2aba08bc0f9158a5c9455e41118ea20edc1498002821f175c02b41039982000a07cc5d701f22b0408185e10132015c0d686ba820703e456085e3001e2acc2f08ab9013216fc02b81ad0a263e3c2b785c3156d03e635e80f91566260400e85d70ed61cb48f981ad0a26178c55e8ac3156a33a43898e33017e221437389a9156229ecb658aae81f3178455c85d700ae144c2f18abd156a5dac42f8ac32fb22ada07bc057156e01ec55c8513110501ee07a8ab70bc201ec2ef8ab480f7015c56180f7156601ec2148abc81ef2b0c2458057158a16cc07b8ab1143a0074289888525420f4c99e9163017e23843e18a7b032a1df41f8823502e2497499240f78e2a143455740f581ea1cc424280150e8218dc55e8ab700ae177c55a972723e62aca07acdbf157e5ad42d78ab700ae2ae42b7872701ea2b1495f801c81eb015c55b85e1157247cc2f18abd1566217c55a40e38e262af206fcf7b1d8e15047bb40dd95fe003c5a2407980ee01e462b898c814b021c2a88604812706b4b0985911465021e92a950501ba021c5408115014a2c02043c08701ba175404940dd8ec60eb43af869715d65414547925515fa021c2eb8b47068e231a052c5d7010f015c043872d13b2088c3af869724aa123ca568f912e0a218c58d40878ec6021c1d683ec81430b9c0538000810f0374a8292550ec60eb43af866b0ce21a5c0508087035a1aec05282e711da58440d28d131a761f544c889750e221cf419b40ddaa0a49543b183ad0ebe1a5c0508087035a00040538023034a344c1ff8950814f2214213842c814b1fcc3b140a18ebe19acaf44031877600c203ec505084101ee2db84a480d30f4c9b1405b8ece191a01fc379007d00f626c803c80b30c9413a405588c6074a027c075038d011e34d89c0807f0e1c087403d81d6234a01bcc67003900d62ca859700f900ce19f8c4e802f0cf400b40319a7a000a013c3e3155d005e7eb833d1dfe0d0480240058e6200543a24003800600fc47a80590007000c2f48005035a41f2001c0052046004c74e8017004e144481280031dee03dc01883fb061604440098005004e408c74e851100f500c600290230026005c74e901f08da000c77b81470f5e21d42c04027800a408c0018ef700263a7407b81270abd005e002902300063bdc0098e9d01ee011400b80272a22407a013c0031dee004c74e80f7028e005c08b87af10ea0014811805b0b05005e002902300063bdc2a090190a76004c28480a12d4900160018ef700263a7407b81471afa35e400b85e9004e3dd40f68031006653cc0d387c70f921ec43d388b51aba001427a871d05e20d543c68fff0ff21cfc18b820b204d00ce0188017004e3dd40f685e900063bdc0098e9d028e00cc0229565203e00c400b80271eea07b42f480031dee004c74e814708c211bc80c9027034e1f1c3d888b51aba14ec0274031802e009c7ba81ed0bd2000c77b80131d3a051c0198045065205fc0c38f37202233242fe901f000240940188037080e1e240238fff10a6142428a816f202e11e401a873f1f62409c10e839d1b96128c6ec4037804e000c80f832908c2119c80c8273202d00c610082071f9e084c7d840278c02005a010c1a100ad005e0018ef7003a06b47ba817f1e6e407c02b85ef0b464092009d01f0026005c0018ef700423cdc01380d101e203a407680011ca237640c5803100aa408c0a6846d014a132426590192232405c01b87b30f6e47943d087a3014e0b0ca7740378026008479b802701a2005c078800101d239440768dd900620154811846d014a132403a84cb2032114c01580031dee062c03980fb007a00dca77943b050607cc7e74037802e009c0768dd90026008479b80d101e200040748e5100620154811846d014a132426590192232405c250807508a6) (q (ReplayFast.packedGroup 6 0x23c03d86370c920cdc3c18873038a1a0447288e3240e21946768547026a2b4a076c73f0dd5038e300808081c322145878b4115fe2cec05f84470852396a06dc5111d4502062ea80c10b5e5ad42eb809d2f463314040409dacf22d22040c5af0102142404e96b50182175c2e9972d0d820b8c0b5961321ca0a7407486eb0c960ae431b81e10e1621cc47291b303ae16dc10f409d8a1202042d796b50182174c3a495a90c6e19247db93e3017a066c9ac84e92e5a175c00e870b2f4621cc47387c301b619bcbcb959102e20274a148eb313ae2b6422489e481b703042d796b50e9218dc32485d30ca202f4b9685090102175c38597a326b2066c9f18fb70d821ba43c182c102ca027406d83ed0726156c17640db8a121c2c8528872817b16bc302409f87e236c2040c2e30102027c3a498850dd5027e04085d305c603042d796b50a124d643248fb709ba5cb42eb85d507e2204c9f1809d9df2143c74f40818ba60b8c06085af2d6a14249ac86d1198a00bc0fc80810e9218ac7db83f12e5a17549ab93e30f9a204c77c850f1dfa400c81a902f1faa39540a5849f04062e82040c5af05c6020404f85d707e20b8c0b586130c7e1cec28480c11f6e5ad404e85a92bc62e4c4a9831f0979027e37586e30d365fca04ec2e302d60274383873b16a1027628496b501821b743c5878f0c7e19c448c96671e3212f2040c5af01825ad428482e3089605ac66281f90ba619dc33a86bd0d7e270c04093570c263edc36f93e30e7603b403e89192e5a0274bcb809f0dee141c200802d1df208cc28785151e320c8474c409d8e7616a40868b9312a60c7c33084bc81031afc2e985af0d7a0304b5a82e313861a9433a8351198a07e40cd870f0dd61d0416097f301e21c7c06687730b5a05c404e932d2b4e020204ec5090b6e19b4048809d18021f145fc409d813a05cc4048c5c813b505c3e288c3188d024661c8c2b282e2f8a040c4010bd20244040809d16ce308c613941717b5027644281e718e231d44cf8ae881033f4c6e78e8f1faa38dc06c808110f502460488af4809b013472c409198c231e46128bef07c231ca047c9ab0a421ce4b7b85ac80f70ee41de82ff066e0fc40dd8f1880f31b04a43863f0c25018e2c880068063252400e401b803600c403180c1151d018e00d80310bae2a4c2ea8a830ba62a1c0318a7f024e1cbc5468ba714a1018e00d80310bae2a4c00e8a8b06ce0f7c14c8a910e260c844da40318b86089400d8079151e015c0188a930d5200748f08a9115161c4c1588a87137e5ef4190801b15165d84472887f228205c4093872f14fa2a34aca85ef00c500c68f0807b006206c4396886280f3006c02b914102e25fdc219801d00f217841978a87044e08fc53f8a7d065a0f5c09a88190f8606840c940798b860244029c2250bcd006e00d80790b86450402b8053011e563435d408f8b8630f2029c6992282170c04897f70866023c2f38053013a0062048c09129d5014e2aa805280f3030400dd141091613e42e1801b00f21a742e78299259214d45da90ef01b64f7a03cc08f00f20e945a48115168902ee31c8d8080f3006c03c80ab8772000a03cc5c3000645041c0817b02f206c42c881270d9249cc174872f2a3a01e492590ef0caa0cc40e1401b803602ac001808f0b9e04541d28b488157006c04780ab00ae023c08a8adb15de0b3cbfc862e815747841c98115167a2d2444f88d710fe049c397945d1685006e0478b470036177c00e8b270e4602ac1c980bb15d602f459c8b450d2600745a387132b262b5a05ec5c3003a177c245869d259228c423d888481772d1c8a08171253502ae2e78003074a2d1200dc08f168e183c58680bb003a006c5a280ab017a2baa00dc01d168e45040b885cf072602f4575801b21320dc205ec1b10d4502ee04785e681371a3c281408f811e009c2eb80570b8617848a08171091647cc3968863024e043475e8d3d02fa026c19780bb01321b245ce83f681772ce45a28aeb0d1e08ac1b9408fa28205c403d91f30e5a218c086811d1a76023c4568b38811f1a6435e81ab169501ee2e185e101321b2409085d700ae47cc3968863024e06b4047832107ed01461738f62804f009c24880f9158a014403d8ac32d6a2b040da811511c229ec84b974b279e5bbc5588393110a46a4557407b803a02f456080e100ae01ec55985b5017501ee028802709221d4405e8ac101c2015c03d8ab7212a13e407c8ac50bbe2ae4bb088e5240e1a1435480e32f7a2af41c98313289a14dc211959b157e1cbc08681270fce14a469e40bd804e17540138051092203e456280f7212a05c405e89571b0a2af421986fb047e2ac205ec0f9158a015c01380f70bbe2ae455985b501e9014601380f9158a16bc0288ac3017a038407b85df157203d607a8abf0e5e204443181e105de007407c8ac5155e5e8cbcf91ef232503d607c8ac50e46009c35791990b962384558877d12d222ac53d40e18baa009a05ec0270baa014456085af00ae01ec55b85c31566007405dc0f902a62b1203dc12515850146013849101f22b142e285c70b822acc02b80f5158206d408a868709ce23940c18a7a804f009c56180511566003c56096b50b8a170407a4051804e2b0c028928500ad01460138ac30b8e122c34e80f9158a2ad435a87652d6a0e4c56081b509ca) (ReplayFast.packedGroup 6 0x1db44718807025903d604985e300ae007401081ad092247cc0a3943901e9051eb77933f0a9d050e17a81e70d66448205dc721017504f640d8ad28227044c906829a814f024c1738035014e3d8209cc393265e34f2099c76b057e0fa2068c0d11d8638940c88f66825b4cd456b412581260082091c09300ad047e58d8103801e2bca049c5d70125007e00f8ea9134e413207cc3a1004d024ea2280f9250a096c0818093003a17542e9811716722a3c4478b27161a42441e99772822f003c07a410d86b62c6a081c5c101ff021c01340a58ba601aa049c5c1010e16448f08b550d92024c05240f98b8203e492a8b0081f351145a380f78baa003a07acb01022a2a02049d749012503be39180648043008400e40ad815a00b2071d25f1c520dec71340ad891616fc35080ad098502ae19080aa81c3076463181de8197032c44240d19bf206140c440b3951e2694586406380362a1201ac2b300ad001e00382ff0dd600d439c873f016500d618c80070c9643e417f838f05c615240704007800e03dc07180ef0242512c03182ff01a203d401a86dd0e5a038207ac0f50a3e43e416f80ff01f21d0207fc2df01ea147c87c80e305fe13b407cc72d07e103d600380f701c6047c37086df01ea1f5c87c40f585fe149407a40f785fe0e3c26a851f01eb2e4c12f8332800f038c17f8007071e147c12f82190665001e07180ef05fe0344a258e95000e4ed4b118071131a18ac5ab86df06ca16e487c40ef85fe1cc449e87110976148463740ed85fe0e2c2cf827e81c7038c07680ef0a9243e2077c3870ed503b617f80ed0671038e17f833901c603b612f838e81c70bfc19c80e304be43e2071c0e301da1cc41f882df028503b607182ff066a13fc07640e385fe0cd4071827101db1cf438840e385c603862d181ad06c9036e138871081a308844b340c9879a2b5a062c01b160102f61db81028153016c634409f8e6204f449e85870fa21c1465d409d8c261baa048c01b152216d4540408191aa238c94b407b90b2217483f88d5252d01ce019874880df2d2457688c315b100c61888026803f036c754400d806600343a240178faa2bca006c0330e92194432986490ba64f8cad48029018217fc3969359003e4f8429881652856510425f960d0b5a00acac780e921de275c0fb800d0522005c5ee8b5917ca0f4c39b401f80661d242e9872d26b21924ad489d50bfe5ad401480c100de01cc01889e12b2216b406289d72b32007c00b829117bd01ce5798fb70bfe01ec04f807280f70af42ed800280df00cc3a480c11f6e17fcb5a802900de1374754407385da59bc3f483bc80df00cc3a480c11f6e00a42ff803113c25644754403183fe174c019874926b258340b289d5066a0cdc0dd893501e200a4a7e85ab006100ce2ea81ff05c600cc01485d30bd201bc03980f101d21bac225864900f607045c985a9006101ee07886eb0c924f8c074801f089603a407880d1003a2214148826d1c8201ec76c8e3b03163caa03dc201051239ac7308df301523832037d0e505c500ce171816700660864b0686ea806761f4019931909f21c12019c73b0dd500a62d796b500f6018c014987d005201ec2c885af018200cc375873b03de0d745ce403380f6164405e4029810201ec037924b2eea03042c885af12d65104015985700521944a1587d10846174c9f0947d0c6e1c7c42196b500c6192c0cd81650352048c074801f17ae0fc4671958f02e243e41c9809d0cda00cc048409d87e251f401980011b6e0a1c5f040818b5e01ec2c8977527c2492cb5a806301e20594309407b80f216bc0608af3010220444e486492a9a01ec3a4859b0b321bac04e821480f716bc04088110ba603242ea80e101e20b7c03d860481c3204410b872f096e12e40a198848193020432486ea810301e42d796b5010203242eb8c9e819317542d796b500f2020464b85d3192231ec5b085af2d6a174c03c80811922030457984810e9a032464b87270c121bac3a4859b0b320a740de8bf5179a3b7c34a90c711c9032604080790b5e5ad42eb8c9f0baa31ec64b86af0ba6324422380c115e612046168911079a295c4dc88e503c2212c26880b9003e0b7c11090e50971027e99687d4813b03bc3ea408180f217542e98b1914122c0c0408637018201e457984810bae2c7c2e98b130d5e1c9c30486910e9616bc37586270ed22394425889109a20a3444282dd05be12dc25c987d0e91020603c85d31626175c58f8b1914a22c0a03dd0cb1a8e29344e440798182142404096830b32166c2b685af2d6a174cb96801d0bae13d403c81bd053a01ec1c9809d110a17541e987230d6e0c5486c88e310ca15144a7844101c21c54064407b8b32166c0de960d018216bcb5a8509003a174c03d80e30e72194c7408a4f1232306c0ef809e81c700742cd807b0b320a740de85d521b228f4b0680c10b5e5ad4284801d0ba6291cacb85ad276a2914665809fae5e2a84187408f8806000a03dc59b0b320a740de85af2d6a03042e9972d09ea14242eb96830ada1cf415685d5013a22141e987230d6e0c5447188650a8a253c22080e10b6e1c54b518a8080f302042cd807b00f2038c2eb86eb0e7e027a03dc0e30b5e5ad406085d32e5a13d428485d7003a02042cc859b0ada02741e9872301da2fc46d883bd07723acc1bb85d50dd6)))) (q (q (ReplayFast.packedGroup 6 0x1c5427a865a810f18e45159133138901be95688d711b246cc3bf85f70ada33145c78740807703c49f240358922122c06785d70076312458a8035018e30fc38a85b70a3900ee248848b0da2175c01d80cf011a02dc0378087015502de5bb8137016e2dcc38a851d0195023608f8c3b188a032c2da89ae80df1a1436880cf0bae1cb4248848b00761784037814f02d202340d088d10b66052a0b4cc49006a29b41478c3e819f175c0678491091605a40b68c3a819f1b4424880cf189105b63688491091600ec0b4811f0b6a178462380990b4212220b4c6d1019f122c067803501962dcc24580ab09f21cb460a85ed079606849ea8c04819f1244245803b003a124424b8283019e02fc734416583960e8c115839b1a6a26720afc2670b1905762ea94fd24a2338a0adc09d0c26499c3a4415985fe09420abc3ed143a0fc20aac115023101be2d385ec800b00140374091800a02420a9c0051a8502f600280bc81bb001406e4151800a33020a7c0050579053600282e0829700144fa4149800a0bf20a3c00502a104e600281dc826f00144864133800a078a096c005308d04ae002899482530014b7e4125800a3f1a091c005128d048600283b8823f00146264119800a2a42089c00515b104160028b288203001457640ff800a2c7207ac0051681039e0028b0e81c3001457f40df800a2d12064c0051691031e0028c58816f00145bf40b5800a1742055c0051885029e0028b3a812700141db408d800a2ddc5bf8b7d16ea302c5bc4089835e508437b8391092a125c016c3070059020e237847112b9005e00f801680eb08441028a3e80db00141de4067930a01b2022c0050155009639795852d1e254a00ac2ff127a58848a088630e5e022400a950d016a02dc012849700ea115cae485e6802b0bfc044823b127a00544c485e6802b00142d7962105fe24f4431871f0e5e0224985839300ae019c010823b2cce0efc0d680450029019e0028b29150e2cac50a8b24808b1a0417f930b0726218c38f830b06ce3714022930e802b58848a0930b002a273c0109476808b011404180fb014e02343b6806711ce23a43bf88270bf217dc0d980930815029e07d8083008a1d6446888d911b61dfc41385f70366102c20680938aea08349f988f90f76203c0bb813506bd02360028bb9026a30e2044c1ad00420fc44098f7e802b0d8c2cb8121002a1d241528d0480cf42943b6406381922d1a02cc0631501012602480450a9900fe11882b9219a09ec6148c3503ed00d60658c3e80470c0431a4015863e2752002c005012600840d6801d004647cc00a85e70d4600d434b96b5090a0dd42d183770896343201ac0351f1900568f98005267e024c01081ad00ce008c01f91e9014d00160338b5f0b8e048c0498021035a001401180590bc2022401a8485002a0fb40b6408987da3de202cc0930046179c2cf85a10b4617142e38021035a019c00e8005027200fc3968035011a02243888b6f04c23dbc339877519aa361c674875d0766016413d4087851e032a033c0930046021c2f384ff0e6217b407386a305de019c00e8005035a008404695050b5a05c402b848f023a044c08b8a93214e0e4c163408d8046024c2e380351ef1021e03380230126178439691f3010e17142d1859f00421c440468099091d023643589d90113024c02b806b006a047c2b78f8880cf008c04984850fe6179c04981ad090a1fccb5a801d0d7a1cb43b58b6f011a12d201fc5e10e5a2dbc8f980230d2e5f643b586bd1b7e5ad460982390b421ffc2cf807d026600fc0334005800a02a42f08005077e008c39689d90ed647cc5b781190b4602241df80c7142502260498021077e1dac1378430800b02240928093035a0efc1d78023000a47a43b591f3014d00161df853d012602241d680230bce005439886a314aa0df406f80e10b42314433f80050e8215ac314985324d227dc40940e181120efc29e80930046179c3988a55141a204a06fc023012619bc3ae95a0818f024c09b4089804604148538093090a0efc0d6801d006a05d201bc01d079e2212011c0ff0b46124407f85e300461d740448037012606b400e882d1a1900de049803700ad02265fe83ec806f008c04981ad0bc603d401383ad07da02a40b6402381fe17140118093035a178c07a8491090a00dc28994bb025604a4a4c828b02024ac41f683f4806f03fc2d180ff0b8a008ca6c8093035a178c04483ed006e024c07f85e300ae031c2ef81ad01bd031e01180ff0b8a024c9d28169124a0754aeb85df19aa0382011c0f5004e0d24049801d028e06b424283610e7a20b4aeb80c70142140401140c78bc603fc2cf80e6804703fc07a802706920d84aeb8761012606b42e380231ade031c6c6844f0259051e2ef8147012603fc0d685e301ea009c02b80df82ba00742d184d726160fb4054806b031a284c2f880de828f024c07f81ad0bc603d42d1814707da4c2c0134147804e00740ae8c66825b03d401386a7069103fe07f80f5825a178c07a830b0922051c1f796ef16f5051e09685e3092203d40498021035a0c2c24283b312ee10047bf412d8bc6124407a86970d7e19fc18589f712d212146df837916e206fc4428093004206b409681471e9a3d54c0e8bba828f0f3cb03412d87a23dfa07ac5e301ea04b42ef8b26825b2d1c00e83d30e46) (ReplayFast.packedGroup 6 0x1140da88e5022646cc01180a7134a039cbb380f50e5e182c3a2836304621bf416c80af00c20cac5c240238182037c354856d0b2203fc27a8a4b0039006e007801b0192177402580dc8037003c07080190ece174c03585d501ba039c011872f029a03d4442860900a5003e0408045003201ec0078b47167a2b6caf5801a801f01ec0438111010201fc264806f00ae00641cc800f160201042e98082808316442e48b3d00822d6ca1f408780320e640014081810201fc35a806f00ae006401180291711020600c80811672267c56b408180320e640da88e10efa227c32b8b1700320e640da88e10efa227c03f84c9001e2be400c8399036a23843be83c7212e5c1c465407f8032020403f82d31595020603780570baa0202041c08d00d50206037835700ad01fe037803480f7043c037c06f009601fa037c01900de221403d801c80df00641cc801d00de024c045406f803201bc2f4801d0732020466788d90efe01144d491bd0bc6399a040c06f0e5a007402289a900320e642d785b50b661784579809909f2022c07e86c880df00742f4806e80ff007400c8399034201fc2d99389119e23643ec877f168e4d3c18e407f963601fc00c85e9008a0204037c3ed00dd02064d4867d15fa16d4a0788d90efe42cc2f18b0c80ff00641cc85e9035a06841e288850a9e08b4396886305de0db48db88db113e2ce203dc1a107320ad44118a9880df37dc02dc1ad00423dfa026c7170195012e022804b009a48fa025c04d110a00641ee869b0096016c59e95eb15b5016e1cc822d18be1adc345813c809708b406481130d6e1c948aa881b11ca238c3f788072472050c07a4023818200a400c802300b60384053804b0126054403785910c065a0c84780fe80df00cc3a2405b8046174c03580c10032016c57c804b004e23ec14b404b80de012a02dc02300b6009c03786010e8901be019873f06c2166421b86ea80b700a400c83991376233c85e88d50ffa235c3f280c12e12174c03588fb03ea059444284e90bae2a4a025d77501821e3c3a287430c06194c14087d48047008c171859b0c320112011c5d300d60304014801900462be40708af10d161c4c1cc875b119e41fc2eb8b8b1601008e2e9806b0032008c0738481014e181c346804b110a014c2eb80c880a71ad41e3973511ca554c274811880971d3c11686b90786175c448804b0191008e00c8691004601344428c5f06ad0136274804480471a440148019073201143ac88cf170e006e27488848033006400d8aee803301bc041806b00461cbc574805315be111c563801900ae040402d804d15d65d84528862711c618dc126924b15c1016e041806b0e5e2ba4563805315be006402b810111ae0d0c8d98ae10b22016a026c01900ae00a46a481008047020c035805315be006402b8101244223843be802315d600a46a4402380de014c56f808300d6040439186b50032015c0268c650d0a003c12a811515ba009c53f811d00f62b8438a86ed0726563c19a802310b602b203dc0192eea015a037c05315be020c0358101244223843be801900ae01340378aeb001e095408a8add004e29fc1b086a12cf602bc04a406f8032015c08080c100662b742c896c515c1016e0298adf0e8a1d243988637118a01aa026c01900ae07fcb09957b00a6006402b8601001a2bac007804515ba1a840268aef0e5a18ac249816b0a7e130c73888a31c710136029801900ae18040068aeb2c26007456f81010ece016c12a8027023a2b1c1f6806f00d61c642ae80e9009901be29d81351805014e00c80358baa015a00dc10f0033006457785e300322bbc080872d006a006c38b8715004e0dbc570403582021a2c573401b95be0064577872d0bd2040400d8aeb0d7a1784573804500d6008434d976b00de28e456e91410271006e56f801915de1cb4080807f15ba00d40298ae10036218c2e191410d42042c1558e770c9d014e2d997832ebe235c2b6887f2e561d0200cc019119e41fc040876701521db200cc10100322b744e28ae68033006403d80530b86098c00d4081803201ec38f87230e4201ac5748587143d00665758019001e014c56e401995ce01ec080871301022ba42ef86c50e5e01ac00c89bf0b6a2b72040c10100f6021c31c8add003626944428d2d158d014e03d85c30ece17a4029407b820217a457081390e2a0da4078806b137e13d42b7807b01022bac28c8865084642fc220811f15ba1a6424580cf098229fca8693012e22233cac18ade823f2b84078806b06d2040438a85e902720204432915711061a449848187003903c61b486a3023a03c4467907f0bbe5b3c56f40f195c20404b62938915ba34f4067c10115c21c542f48139010601ac4df8aeb0e06221435b8ae7086a44e2041c1010d4604740884055986e020c02a90648197485c84d938900b102de0368153000500668a085c3024e218c00d83d52b1e08dc00c4041967a010431c8b42808318dc02040ab95b602ac324948681571a6c11a80b7131202aa05bc7031142202c44d87fb05b62d0c39480c917060efc05b81e1219a48744b080c78756009a05bc9a113460e4c1d581c51486009a055c2db0d822d0c3948b110d62032405b96f9273e576c1c983ab004e0bc4381835316021a4405540b783c2189431b948681571c5c4d181c510020c5a046c0c9163e)) (q (ReplayFast.packedGroup 6 0x2b5c396871f012a00d606f8693014a32cc6588035013502965a383cb026a037c01a932b251e213c47186f3083a321a009c5bd0b221b2406f80070025027e00e8ad701be025409a809f265632cc64780071de5027e06f88e5240e213459c409580922b5c06f8ca7194a328c00383cb109d02161c288628093012456b406380322c6a024c5e10091014e27f87310b0e1d14093809f045d012600280df000e000c024806300a60ddc49e40638ba6037c0038003257a018c02d405399060222024c0191736178406f8019000e327409880030fe6303a01ac6b50d5e322200cc0df000e014c00c80df009200d2029c0df006a16cc38a8757119e00643068bb6809317845d194ad2569006606f80350b6617a40248053003217d41f64053806a01240d080df0b661c54003875711b21dfc2fb88db104e0efc20583510ada18aa024c0df006a16cc38a80070eae23643bf81a10bee15b42f49349035a225c2fa8004806b02145938035021e00745a380df0e2a466c47188e110ca1df494e96c501262bf487480b3167e345456b4035910a02145938035003a2c3405f810f168e00741f2831511c21df406f96c509ea1c54586872307ca0c544718865009223a441388e510961fbc35b80df1282001c68e86ed0cbe197497480530ee1024e02080de812305c4030408d820a04d4089408b83fe0bb2043cc531d0d020e07593e48103007404085d7079e016a040c72d152e221201ec03d053d01fe00381e880f7001c00140338e7e00ca03cc0072f8901be397812680d7050436d40659a7e27e40fd405992a60012020c059008213e454240418082001c02880028083001c00e804107a61c7c3b688e10efa227c54540618e6200546c4405980c2001c02c93250e2a5f1403c8a8e80c3001c02c938900ad01060208a9280b3010454988cf20fe00741e991652336010c02c85d30baa2f1a02cc06117a1010e1e988db104e23643bf88cf0f8241fc46a885d0e2a001c0d085b312b219e49948059081610342bd85790eda039410686f905aa59343fa80430fed01862ef8bc880b306842d985f880a70b24165805309a1010eae68043032d014e23091d880a301440904045800e0114976405192a601b2020c041000901168b097ba8083001c020830b00710106013810f0bd20084396800712a613e402092b51509010617f8735150d00e60368002803306b40108f90800f00141d183990726009c08e80072c424aec0b88179077e00740ac871f0e5a00e400c919b11ca238c47088e711d2481c8d9880710ca1df43e1882700821cbc1f880510d164ab4022805315aa565409a8021080610142ea802906962c2c59f870126ba03ba029d62102e2007402580532b2a065405c8059159625a424886cd15ae18e4311405994a25d9c31b948715ad014ebbf86af003a008420281a10baa00a405d8b0d15ae447c52884471a2a04d40f2863b01e5014600383a3000a009c1c9962102f205643978399023a00e400e80192336238c432871f02e22b4c59b9595026a1abc01084030ac6175438092f91611012e0ce812f0325011600e962102f20564396871f077e05c40cf9595032a036406b840f00ca0d4456b87730ab2055a020c861126500e61c992bb0d460e4cb10817902b21cb45958b3d003a1cbc56d915d07e22d0c09a80ab168e18e401c8ed31e2a100c39d8eee80732d0c59e8b470c7255ecb0986551e29006600280070746009c1c98399023a4aec35183db164e1a6c4e181ea800f0e8c0028027074a00e400c8007003a06b4010804500822a1a022c149074a2a4c1c9853b0e46220c1b28a850ada024495f400780320e9400283a3004e00e45498007150a0104543801514fa05c400e80212b2901061d18027073204743514007874a0e8c0138399023a001c3518a86800f00640a483a5000a0e8c013803915260e4c4978883151e066c003401983fe0e941d18005004e174c543803915260e4c00e919b11c6219413885d512a62a0c0208019021a1cbc53e8d15151901061c983a5000a0e8c0138039152600742e98a87233623843be804500825b140608a80808b18040034041874a2a142e98a870baa1b2494892f7223200a44c740398726030a011c2ff2c420e4c02b80390082011444280230b6600845f68a84808b08ecbd18045150a29f44449388808b5e8c34986a312ca1db4470877d271260840868b6b15e5010602b8125023203fc1e9811501be0104442823b16d604ac96086a3020900e602b81ad05fe588402280c9024a046407f872d0bc24d1408288850ade0b140898b6f026a3b3c760803919aa0b92022c05705fe0e4c022934515b62c7c9c488d510ca4b8418c8b2a808b015c0d69621110a011400785b30b6a00845428af3058a06ac028404580ae58848b18a93150a00842f092b5150d008e02b8023024a0464020cb952315008e99488e10efa4cec9c492f100b1006e3428683014d00662848a8f01ee0162007c133018a04b2002c005001e0064396804b01be178403580990c56044c0b0801d024a06b4a134019801e00140648019078e0fb40944005814a003c00d80c101be175c06481b511c2425c471880711ca1fbc00c83c70a761c8c0898023110a0fac166800523520a540008171028602e49a380f50e5e293c0c7801c8047003c00c801b0182175c05e80df0192) (q (ReplayFast.packedGroup 6 0x28405c803f059e000401a82a700d500360028023001a00bc00e802727a600ce46a88071811007e00b80050046003403d801d003e0bfc083837f004e2b6c5f58cb8803f005c002801d003e00cc95480a1017200fc11d82cf0722000401a93b52672024c3214033800a008c006802f003e2c7c38a807911aa201c608801c803f005c017801d003e009c9e988d5119e201c83f933500a1007e00b8005003a007c95480a1017200fc11d82cf0722000401a93390c8603ac0ae402f802e0014011800d1655007e00b80050046015c00f805d1655007e006801f00ae00743428017000a008c0d0800700fe01ec58f837b1b1245042d780331601007e00e80050046007cb34805a803f0014bb088e10efa007c95493d3004d007e08a80b8802f005c05980c90ba6015c27f8731000a254c02981b501fe239c3bf85df0146039c272801d035a00843f085fb0b5e14445d68e86802f005c0298004802f1a142e980570166005c58f940b00f6236c41387f3004e2b6c2e980572f76007200bc0050d0a174c02b81b511c21df4a05835b04aa031c03d400d808201ea005c1ff0baa002c2c8800c8017005c3028017005200742e985d50b36007c01e9597015e3844017800b2019018601393350225016602c85d5001901662e980130ada16440648b2b16022c7c9448b3c803f258c99c82ea802f007caf180590bfe18042ea80170e9261f400089cb01621b4c2888102802f18042ff801f265a578c7db8016803f584c03080590bfe180400e85d30bae17549ac801f297e619c0c783ed2c42045a00fc01f0205018694f84192f2d01662ea860100190146016801d15b6466c5674031822601ec0188041800a045412a80270756010201fc09f008100c656d802d8166004e2eb8005002300442d4872d12a600fc2d5809b016d004600980112b52275400291e90e5a178c01f8057035a00b401e809701360142009c5e128ca00742f18011000a004c54d80ad219e47a40b380cd0062007411e8059005a018c58a803f07ce004c54d9853087e1f2c28a87df0b3e168404d96b12c4e01940178377172500c60168063003a00fc052848b000a026c00983792d620192016c01d01aa004435d85e102820164031946500e201dc05a80a5000a2d5c5fb4011802202943968063005a0de41c180da805b02540188062802301642f090c100c600b4008803187ce0012016c05500c2019c017803b2d41004602c85e12182178c0669683003a443c0318459002200b404e81630062025412380d4806316a406a402d80b200fc2f090c119aa0b9401d8031000a026c24b85a7005a22f202cc72d00b2001404284f900c6051c17685a1015602da042c005010a018a01ec66f007a022202cc4f900b102ee37f81128173010408c408b846a00ec04540b380460012058ca05005d02be7c88f13030e40fa04fc2cf013e0002019c4e711a1008e3688022801700cc00540ad82b6002a04ec09d001502ae129800a815302ac0054025804a002a014c02900150296197800a801b0034005407380e6002a050c6d10141028e36880dc813f1b44b07409b8fda002a04cc0c10015025691f800a81271b4426d408b9786002a044c9e10015021e5a9800a810727240054047808e002a040c9b1001501f64c1800a80eb2604005406d92d2002a033c8dd0015018e3b5800a80c3204400540558c92002a024c6c1001500fe35e800a80771a6c00540398d32002a01ac6d120e500c6371800a805f1bac005402d860a00b2011d1e9110a0a0c00580230b120b34000803b05c5008e0058283005e0b340009347220617849a3800b0132050404186da80271cb44a9801309f2008a017c72d01460a0c005813f01020dec001801d0e5a4d1c881851b1992452c725894b0062021a015c449007100661e58c4a801b0034171401381da0bb2008c49500f9002e031800500c216f4005808901160ddc431872f212a19d433780130bae0fc48a085910d9201b417198672b4e0b6401f400b809201842ea85bd0b221b2456b801d0c22004c00290ef2e9201c492880110e5e002a008c4f901be218c52a8385000e0f2c726400b802601842eb8005002217542de85910d9243bcba4809b00e24ebc024929122322b5c00e861100ee13e40bc8a0b087200ac0ed87e3026a1cac92880d31b16051487584230bd2006401a865503ee090c02a800b013e00bc8ed8f4700ea08244e6402f9d9e382c3728ee9154a3c1a005c0d31b160e4c95e806701a2072462d84ef0016128c849401180922b5c00e80610b7a18442ea8591252244643648013000a43bc03892511b16051403b84f902f2282cba490eb02f6175c245812700de025432a871f005e015401a824312be394c367828300224af40af80b103a2345c6b087f6802301842ea800500de004c2eb8ad7003a01242de86110b224a4488c8095024e1c7c36490ef006a257c367848b1ca613ec11f817b02f2123403884230712027c1548010806b037c04984490069018627c801d000a2b5c030872d055e218c0d680a514aa0e1406f800707964c547b640a5860a17d432c406189f20074002804900c205c42fa94f880c300740d68005014a2b5a009c4f9003a001456b89530e5a004c0d6806102e2029606f800707964c54988409b80922c9a009c01d000a004c1d58093072613e44a9872f0baa) (ReplayFast.packedGroup 5 0xc01680c9003a0024002801d000600b406480a7001a0414391800f0baa015c09297a511c6239c42e880710ca1dfc3e1800101fe13e40058113266a00640488026800300042ea8057000600b40648723000e41e485f934f01c211042d7807c801f000c0068105000a007401680c9000e046400080e72e6a239447187ef109646cc403886505f622140308049047601d4070808d001e03d402a872f004a013c3a0400f800600b406487230002111c46288c10a9618dc00b8056801b174c27f8731001700144a98027000600b406480070232049407c80ba80130f8c0894007800a000c0008013019201b4073800b00ae1ad411a803b0246001c29d873109fe254c013801d024a0f4c95088e511ce23a442587c3104e0024006888504ae02fc9718393032a065c07086ff0346102c20680fb18aa0834165813b0b5e138c034400d8006002c00381250e6213fc4a980270002004c064804702260e4c37f4009800205c42d5819501020422003c00b0002004c0454003800e002400580030ece179c001800b00ae003434980090002003c00897a511c62384432877d28161d54c1186f3002a020c02a872f127500560028b1300de2bd2008c00300122592007c0030012003c02f97a4801f002c02b800d0486002400088e10efa608c978889f0b5e2be401c84d300f90036006800b80020264005400d8012001400187670002022c05c4009800e0014001801d0e62174c02b84ff12a6009c0988009009a233c2ef907f03990026001801d0e62001427f8953004e04c438b80010ba6015c121806d001200340938acb04b22b22006c003003a1cc400284ff12a6009c0988acc8013001c021938880070014003800305fe006c02b801d035a00840088009001a003c3518b2b15b601fc1e58b1f2cc23622004c003000a0bfc35185af0006006c0088021003a015c0028b2b001201fc05c8b1f1156233c3e0801515b605c433d4011800a0004008401b8002026402c400380560004009801d004e1c5c0038001000600342e9809900522cac580869100661d6a00bc56d00e500360028001015200dc4428235003a001c02b81ad0042021c58880bf0236038c62a8b008007000c004c005000208d404381ff0bcd000e2d7801d004e174c02b804515b5000600b80050046000406481b511c6201c00e810500c2005c0028367004600040648115061605541d580030752207400e8105036a239c3e183d32c4205c402580a70036238c40388e510fe1c8c0918031011a19ec0cf8405011e33ec1a686410011000600b800500f6007c1bd800d0756)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34589 : (runProg 6 (evenMask 217) (s34589,get4 s34589 0) p34589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h91 h96 h104 h109 h111 h114 h122 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s34589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R Z7699 u104 104),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z4506,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1617 32),Z5312,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2487 111),Z6907,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3758,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z4756 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u53 Z1874 53),Z5733,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z7071,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3987 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z4848 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6126,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z707,Z4149,Z707,Z707⟩,⟨Z1481,(R Z4978 u79 79),Z1481,Z1481⟩,⟨(R Z2267 u60 60),(R (R Z6598 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3339,(R Z7462 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7759,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4586,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1706,(R Z5430 u91 91),Z1706,Z1706⟩,⟨Z2623,(R (R Z6931 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z228,Z3792,Z228,Z228⟩,⟨Z1160,(R (R Z4775 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1937,Z5800,Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z482,(R (R Z4010 u14 14) u78 78),Z482,Z482⟩,⟨Z1316,(R (R Z4869 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2162,Z6234,Z2162,Z2162⟩,⟨(R u57 Z3010 57),(R Z7301 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 Z768 32),Z4210,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1511 32),(R Z5022 u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6694,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3386,Z7502,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R (R Z7796 u64 64) u128 128),Z88⟩,⟨(R u117 Z1069 117),(R Z4677 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨Z2678,(R Z6976 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z302,Z3839,Z302,Z302⟩,⟨Z1182,(R (R Z4795 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z1973 u104 104),Z5974,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2836 117),Z7190,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4033 u14 14) u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1349,(R (R Z4896 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R (R Z7387 u64 64) u104 104) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4290 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1554 32),Z5108,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u109 Z2377 109),Z6784,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3460,Z7576,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3713,(R (R Z7832 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1104,(R (R (R (R Z4736 u14 14) u78 78) u79 79) u91 91),Z1104,Z1104⟩,⟨(R u4 Z1825 4),Z5661,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z7018,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1221,(R (R Z4816 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2034,Z6042,Z2034,Z2034⟩,⟨Z2898,(R Z7232 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z580 68),(R Z4094 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1435 124),(R Z4948 u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2230,Z6466,Z2230,Z2230⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z7428 u104 104),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z917,(R Z4354 u91 91),Z917,Z917⟩,⟨Z1571,(R (R Z5216 u91 91) u114 114),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6865,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3527,Z7641,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,(R (R Z7711 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4528,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5366,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6911 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3762,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R (R Z4761 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u117 Z1903 117),Z5743,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z7084,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z4853 u14 14) u78 78) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,⟨(R u121 Z2938 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z713,(R Z4166 u114 114),Z713,Z713⟩,⟨(R Z1495 u125 125),(R Z4998 u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u124 Z2274 124),Z6634,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3353,(R Z7474 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7769,(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z4602,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1729,(R Z5457 u91 91),Z1729,Z1729⟩,⟨Z2645,Z6937,Z2645,Z2645⟩⟩,⟨⟨(R Z254 u14 14),Z3803,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1164,(R (R Z4780 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1945,(R Z5839 u114 114),Z1945,Z1945⟩,⟨(R u53 Z2808 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4014 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1322,(R (R Z4874 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2173,Z6250,Z2173,Z2173⟩,⟨(R u57 Z3014 57),Z7321,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4230 u114 114),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1525 u14 14),(R Z5037 u79 79),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6716,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3415,(R (R Z7511 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,(R Z7806 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1084,(R Z4692 u114 114),Z1084,Z1084⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨(R u124 Z2697 124),Z6990,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3861,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1187 32),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z7194,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4042 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1363,(R (R Z4903 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2213,Z6342,Z2213,Z2213⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7400,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z879,Z4298,Z879,Z879⟩,⟨(R u32 Z1558 32),Z5141,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2385,(R Z6800 u104 104),Z2385,Z2385⟩,⟨Z3470,Z7584,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3722,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u68 Z164 68)⟩,⟨Z1114,(R (R (R Z4741 u14 14) u78 78) u79 79),Z1114,Z1114⟩,⟨(R u4 Z1833 4),(R Z5687 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1232 u96 96),(R (R Z4821 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2047,Z6062,Z2047,Z2047⟩,⟨(R (R Z2909 u104 104) u128 128),Z7243,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4116 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R (R Z4956 u79 79) u91 91),Z1450,Z1450⟩,⟨Z2235,(R (R Z6491 u64 64) u128 128),Z2235,Z2235⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7438 u104 104),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z938,Z4382,Z938,Z938⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5247,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2454,(R (R Z6880 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3534,Z7656,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7740 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4546,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1659,Z5381,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6917,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3778,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R Z4766 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5759,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2761 53),(R Z7112 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,(R (R Z4001 u14 14) u78 78),Z440,Z440⟩,⟨Z1300,(R (R Z4858 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2149,Z6178,Z2149,Z2149⟩,⟨(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R Z7286 u64 64) u128 128),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨Z722,Z4182,Z722,Z722⟩,⟨(R Z1499 u125 125),(R Z5008 u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u124 Z2280 124),(R Z6654 u104 104),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3372,(R (R Z7485 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,Z7778,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4650 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1738,(R Z5476 u91 91),Z1738,Z1738⟩,⟨Z2660,Z6942,Z2660,Z2660⟩⟩,⟨⟨(R Z275 u78 78),Z3826,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1174,(R (R Z4785 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1957,(R Z5853 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2818 53),Z7178,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z505,(R (R Z4024 u14 14) u78 78),Z505,Z505⟩,⟨Z1331,(R (R Z4885 u14 14) u78 78),Z1331,Z1331⟩,⟨(R Z2183 u122 122),Z6286,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7339,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4246,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1544,(R (R Z5045 u79 79) u114 114),Z1544,Z1544⟩,⟨Z2359,Z6740,Z2359,Z2359⟩,⟨Z3422,(R (R Z7530 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,Z4713,Z1093,Z1093⟩,⟨Z1808,Z5550,Z1808,Z1808⟩,⟨(R u124 Z2709 124),(R (R Z7000 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨(R u32 Z1200 32),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2003 u47 47),(R Z6006 u104 104),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2859,Z7198,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4046 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R Z4914 u79 79),Z1394,Z1394⟩,⟨Z2219,(R Z6378 u104 104),Z2219,Z2219⟩,⟨Z3158,(R (R Z7410 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z888,(R Z4322 u91 91),Z888,Z888⟩,⟨(R u32 Z1562 32),Z5158,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2400 u78 78),(R Z6823 u104 104),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3488,Z7597,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3727,(R (R Z7851 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1118,(R (R (R Z4746 u14 14) u78 78) u79 79),Z1118,Z1118⟩,⟨(R u4 Z1838 4),(R Z5693 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z3975 u14 14) u78 78) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R (R Z4838 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,Z6082,Z2056,Z2056⟩,⟨(R u57 Z2916 57),Z7248,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,⟨Z1471,(R (R Z4965 u79 79) u91 91),Z1471,Z1471⟩,⟨Z2244,(R (R Z6530 u64 64) u128 128),Z2244,Z2244⟩,⟨(R Z3237 u47 47),Z7448,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z956,Z4406,Z956,Z956⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5261,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2472,Z6886,Z2472,Z2472⟩,⟨Z3542,(R (R Z7672 u64 64) u128 128),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7753 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4570,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1692 65),(R Z5421 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2583,Z6924,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z214 65),Z3784,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z4770 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1924,Z5782,Z1924,Z1924⟩,⟨(R u117 Z2782 117),Z7132,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z464,(R (R Z4006 u14 14) u78 78),Z464,Z464⟩,⟨Z1311,(R (R Z4863 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2157,(R Z6210 u104 104),Z2157,Z2157⟩,⟨(R u57 Z2954 57),Z7297,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4190,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u32 Z1504 32),(R (R Z5015 u79 79) u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2285 124),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3380,(R Z7495 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z4660,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1761 u114 114),(R Z5508 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2667,(R Z6965 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z281,Z3831,Z281,Z281⟩,⟨Z1178,(R (R Z4790 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R u53 Z2822 53),(R Z7182 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z515,(R (R (R Z4028 u14 14) u78 78) u114 114),Z515,Z515⟩,⟨(R Z1339 u122 122),(R (R (R Z4890 u14 14) u78 78) u114 114),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2188 u122 122),Z6302,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u124 Z3086 124),(R Z7364 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5056 u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2370 u14 14) u45 45),Z6757,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨Z3439,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3707,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z156 4)⟩,⟨Z1100,Z4730,Z1100,Z1100⟩,⟨Z1816,Z5570,Z1816,Z1816⟩,⟨(R u53 Z2722 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3878,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1211,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1211,Z1211⟩,⟨(R u111 Z2023 111),(R (R Z6026 u64 64) u128 128),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z7223,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4062 u79 79) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1400 32),(R (R Z4922 u79 79) u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨(R Z3182 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4342 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1566,Z5192,Z1566,Z1566⟩,⟨(R u111 Z2432 111),(R (R Z6847 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3495,(R (R Z7604 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3745,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z4751 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u68 Z1859 68),Z5707,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3982 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6106,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2921 57),Z7257,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4134,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1475,(R Z4970 u79 79),Z1475,Z1475⟩,⟨Z2253,(R (R Z6565 u64 64) u128 128),Z2253,Z2253⟩,⟨Z3317,(R Z7455 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z968 u91 91),Z4488,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1609 32),Z5283,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6902,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3563,(R (R Z7687 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7700,(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4510,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1618 32),(R Z5317 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2493,Z6908,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z180 1),Z3759,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R (R Z4757 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u53 Z1877 53),Z5736,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2754 53),Z7072,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3988 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z4849 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6130,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z7266 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z708,Z4150,Z708,Z708⟩,⟨Z1484,(R Z4991 u79 79),Z1484,Z1484⟩,⟨(R Z2268 u60 60),Z6602,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3341,(R (R Z7467 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z7762 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4588,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1712,(R Z5443 u91 91),Z1712,Z1712⟩,⟨Z2634,Z6934,Z2634,Z2634⟩⟩,⟨⟨(R Z249 u14 14),Z3797,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,(R (R Z4777 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1939,(R Z5803 u114 114),Z1939,Z1939⟩,⟨(R Z2805 u114 114),(R (R Z7151 u64 64) u128 128),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4011 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1317,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1317,Z1317⟩,⟨Z2163,Z6238,Z2163,Z2163⟩,⟨(R u57 Z3011 57),Z7302,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4214,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1513 32),(R Z5025 u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z6698 u64 64) u128 128),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3390,Z7503,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,(R Z7797 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z4678 u114 114),Z1076,Z1076⟩,⟨Z1770,Z5530,Z1770,Z1770⟩,⟨Z2679,Z6978,Z2679,Z2679⟩⟩,⟨⟨Z303,Z3840,Z303,Z303⟩,⟨Z1183,(R (R Z4797 u14 14) u78 78),Z1183,Z1183⟩,⟨(R Z1974 u104 104),Z5978,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2843 117),Z7191,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4034 u14 14) u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1355,(R (R Z4897 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2204,(R Z6326 u104 104),Z2204,Z2204⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R Z7394 u64 64) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨Z859,Z4294,Z859,Z859⟩,⟨(R u32 Z1555 32),Z5131,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u109 Z2379 109),(R Z6787 u104 104),(R u109 Z2379 109),(R u109 Z2379 109)⟩,⟨Z3465,(R (R Z7577 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3718,(R Z7833 u104 104),(R u68 Z161 68)⟩,⟨Z1105,(R (R (R Z4737 u14 14) u78 78) u79 79),Z1105,Z1105⟩,⟨(R u4 Z1827 4),Z5668,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1224,(R (R Z4817 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2035,Z6046,Z2035,Z2035⟩,⟨(R (R Z2906 u104 104) u128 128),Z7234,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4098 u79 79) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1436 124),(R Z4951 u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2232 111),(R Z6470 u104 104),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z7433 u64 64) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z924,(R Z4362 u91 91),Z924,Z924⟩,⟨Z1572,(R Z5220 u91 91),Z1572,Z1572⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z6868 u64 64) u128 128),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3530,(R (R Z7642 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z4529 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5368,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6912,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3763,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1137,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1137,Z1137⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5745,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2758 53),Z7087,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R Z4854 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2143,(R (R Z6166 u64 64) u128 128),Z2143,Z2143⟩,⟨(R u121 Z2942 121),(R Z7278 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z716,Z4170,Z716,Z716⟩,⟨(R Z1496 u125 125),(R Z5000 u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u124 Z2276 124),Z6638,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3355,(R Z7475 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3627,Z7771,(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z4605,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1734,(R Z5462 u91 91),Z1734,Z1734⟩,⟨Z2646,Z6938,Z2646,Z2646⟩⟩,⟨⟨Z258,Z3806,Z258,Z258⟩,⟨Z1165,(R (R Z4782 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1947,(R Z5841 u114 114),Z1947,Z1947⟩,⟨(R u53 Z2809 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4015 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1325,(R (R Z4875 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2175,Z6266,Z2175,Z2175⟩,⟨(R u57 Z3015 57),Z7328,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4234,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1531,(R Z5038 u79 79),Z1531,Z1531⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z6725 u104 104),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3417,Z7514,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z4702,Z1087,Z1087⟩,⟨Z1788,Z5538,Z1788,Z1788⟩,⟨Z2699,(R (R Z6991 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R Z329 u79 79),Z3866,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1190 32),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1984,Z5994,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z7195,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4043 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1364,(R Z4907 u79 79),Z1364,Z1364⟩,⟨(R Z2214 u47 47),(R (R Z6346 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7401,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z882,Z4306,Z882,Z882⟩,⟨(R u32 Z1559 32),Z5147,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2386,Z6801,Z2386,Z2386⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3724,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u68 Z165 68)⟩,⟨Z1115,(R (R (R Z4742 u14 14) u78 78) u79 79),Z1115,Z1115⟩,⟨(R u4 Z1834 4),Z5689,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z7027,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3911,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1233 u96 96),(R (R Z4822 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2052,Z6074,Z2052,Z2052⟩,⟨(R (R Z2910 u104 104) u128 128),Z7244,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4118 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1455,(R (R Z4957 u79 79) u91 91),Z1455,Z1455⟩,⟨Z2239,Z6506,Z2239,Z2239⟩,⟨(R Z3233 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z940,(R Z4398 u114 114),Z940,Z940⟩,⟨(R (R Z1601 u91 91) u96 96),Z5251,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2465,(R (R Z6883 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3536,(R (R Z7659 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7743,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4564,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),Z5401,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6920,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z208 65),Z3780,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z4767 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u117 Z1913 117),Z5770,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z456,(R (R Z4002 u14 14) u78 78),Z456,Z456⟩,⟨Z1302,(R (R Z4859 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,⟨(R u57 Z2951 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4185,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1500,(R Z5010 u79 79),Z1500,Z1500⟩,⟨Z2281,(R Z6658 u104 104),Z2281,Z2281⟩,⟨Z3373,(R (R Z7488 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,(R (R Z7781 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4652 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1743,(R Z5479 u91 91),Z1743,Z1743⟩,⟨Z2661,(R (R Z6945 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R Z276 u78 78),Z3827,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1175,(R (R Z4787 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1959,Z5865,Z1959,Z1959⟩,⟨(R u53 Z2819 53),Z7179,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z506,(R (R (R Z4025 u14 14) u78 78) u114 114),Z506,Z506⟩,⟨(R Z1336 u122 122),(R (R Z4887 u14 14) u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2185 u122 122),(R (R Z6290 u64 64) u128 128),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3036 121),(R (R Z7342 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4250,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5046 u79 79) u114 114),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2360,(R Z6742 u104 104),Z2360,Z2360⟩,⟨Z3424,(R (R Z7538 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3691,(R Z7818 u104 104),(R u4 Z146 4)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨Z1813,Z5552,Z1813,Z1813⟩,⟨(R u124 Z2710 124),(R Z7003 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3875,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u111 Z2014 111),Z6010,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2878,(R (R Z7201 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4047 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),(R Z4916 u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2220 111),Z6386,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3179 u64 64),Z7412,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z895,(R Z4326 u91 91),Z895,Z895⟩,⟨(R u32 Z1563 32),Z5176,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z6828 u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3489,(R Z7599 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3729,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R (R (R Z4747 u14 14) u78 78) u79 79),Z1119,Z1119⟩,⟨(R u68 Z1848 68),Z5700,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z7037,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z3976 u14 14) u78 78) u79 79),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1242 57),(R (R Z4839 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z7250,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4126,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1472,(R Z4967 u79 79),Z1472,Z1472⟩,⟨Z2246,Z6534,Z2246,Z2246⟩,⟨(R u111 Z3256 111),Z7449,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z964 u91 91),Z4414,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5266,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6897,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3543,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7754 u104 104),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z4573,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1694 65),(R Z5422 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6925,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3786,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z4772 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1928,Z5784,Z1928,Z1928⟩,⟨(R u117 Z2783 117),Z7133,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4007 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1313,(R (R Z4864 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2158,Z6214,Z2158,Z2158⟩,⟨(R u57 Z2955 57),Z7298,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,(R Z4194 u91 91),Z758,Z758⟩,⟨Z1505,(R Z5017 u79 79),Z1505,Z1505⟩,⟨(R u124 Z2287 124),(R (R (R Z6671 u64 64) u104 104) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3382,Z7499,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,Z7787,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z4668,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1762 u114 114),Z5521,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2669,Z6967,Z2669,Z2669⟩⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,⟨Z1179,(R (R Z4792 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1970,Z5962,Z1970,Z1970⟩,⟨(R u117 Z2833 117),Z7183,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z517,(R (R Z4029 u14 14) u78 78),Z517,Z517⟩,⟨(R Z1340 u122 122),(R (R (R Z4892 u14 14) u78 78) u114 114),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2189,Z6306,Z2189,Z2189⟩,⟨(R u124 Z3087 124),Z7365,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4270,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1551 u78 78),Z5072,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2374 u14 14),(R Z6758 u104 104),(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨Z3441,(R (R Z7566 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3708,Z7825,(R u4 Z157 4)⟩,⟨Z1101,(R (R (R Z4733 u14 14) u78 78) u79 79),Z1101,Z1101⟩,⟨Z1817,Z5571,Z1817,Z1817⟩,⟨(R u53 Z2723 53),Z7009,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3879,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1212,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1212,Z1212⟩,⟨(R Z2026 u104 104),Z6030,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2884 u64 64),(R (R Z7226 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z569,(R Z4066 u79 79),Z569,Z569⟩,⟨(R u32 Z1405 32),(R Z4930 u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2225,Z6434,Z2225,Z2225⟩,⟨Z3183,Z7423,Z3183,Z3183⟩⟩,⟨⟨(R Z914 u114 114),(R Z4344 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1567,(R Z5210 u91 91),Z1567,Z1567⟩,⟨(R u111 Z2433 111),(R (R Z6855 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3498,(R (R Z7611 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3746,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z4752 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u68 Z1860 68),Z5715,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z7053,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3984 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R (R Z4844 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z6110,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2922 57),(R Z7259 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4141,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1476,(R Z4972 u79 79),Z1476,Z1476⟩,⟨Z2255,(R (R Z6566 u64 64) u128 128),Z2255,Z2255⟩,⟨Z3325,Z7456,Z3325,Z3325⟩⟩,⟨⟨(R Z969 u91 91),(R Z4490 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1611 32),Z5294,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6904,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3564,Z7688,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,Z7701,(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z4517,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1620 32),Z5328,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6909,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z181 1),Z3760,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1132,(R (R Z4758 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u53 Z1881 53),Z5737,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2755 53),Z7073,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z4850 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6142,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2936 121),(R Z7272 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z710,Z4154,Z710,Z710⟩,⟨Z1485,(R Z4992 u79 79),Z1485,Z1485⟩,⟨Z2269,(R (R Z6626 u64 64) u128 128),Z2269,Z2269⟩,⟨Z3351,Z7470,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7765 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z4594,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1723,(R Z5452 u91 91),Z1723,Z1723⟩,⟨Z2635,Z6935,Z2635,Z2635⟩⟩,⟨⟨(R Z250 u14 14),Z3799,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1162,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1162,Z1162⟩,⟨Z1941,Z5807,Z1941,Z1941⟩,⟨Z2806,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4012 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1319,(R (R Z4871 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2164,Z6242,Z2164,Z2164⟩,⟨(R u57 Z3012 57),Z7303,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4218,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1515 32),(R Z5027 u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u109 Z2326 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R Z7506 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,Z7799,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,(R Z4686 u114 114),Z1079,Z1079⟩,⟨Z1776,Z5532,Z1776,Z1776⟩,⟨(R Z2690 u60 60),(R (R Z6981 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z310,Z3841,Z310,Z310⟩,⟨(R u32 Z1184 32),(R (R Z4798 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z7192,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z546,(R (R Z4036 u14 14) u78 78),Z546,Z546⟩,⟨Z1358,(R (R Z4899 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2210 u47 47),Z6330,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R Z7397 u64 64) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨Z864,Z4296,Z864,Z864⟩,⟨(R u32 Z1556 32),Z5137,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u109 Z2380 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3467,Z7579,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,(R Z7835 u104 104),(R u68 Z162 68)⟩,⟨Z1107,(R (R (R Z4739 u14 14) u78 78) u79 79),Z1107,Z1107⟩,⟨(R u4 Z1828 4),Z5670,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z7022 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3884,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R (R Z4819 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨(R Z2907 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4100 u79 79) u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4952 u79 79) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2233 111),(R (R Z6489 u64 64) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7434,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z926,(R Z4366 u91 91),Z926,Z926⟩,⟨Z1573,(R Z5221 u91 91),Z1573,Z1573⟩,⟨(R u111 Z2444 111),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3531,(R (R Z7651 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R (R Z7729 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R Z4530 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5376 u114 114),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6913,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3775,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1141,(R (R Z4763 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u117 Z1907 117),Z5746,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7091,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3994 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R (R Z4855 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2145,Z6170,Z2145,Z2145⟩,⟨(R u121 Z2943 121),(R Z7279 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z717,Z4173,Z717,Z717⟩,⟨(R Z1497 u125 125),(R Z5001 u79 79),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u124 Z2278 124),Z6646,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3357,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z7775 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z4606,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1735,(R Z5471 u91 91),Z1735,Z1735⟩,⟨Z2649,Z6939,Z2649,Z2649⟩⟩,⟨⟨Z264,Z3809,Z264,Z264⟩,⟨Z1169,(R (R Z4783 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1948,Z5845,Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z7173,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,(R (R Z4016 u14 14) u78 78),Z493,Z493⟩,⟨Z1326,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1326,Z1326⟩,⟨Z2177,(R Z6270 u104 104),Z2177,Z2177⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7334,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4237,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1533,(R Z5040 u79 79),Z1533,Z1533⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6730 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3418,Z7515,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,(R (R Z7811 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R u124 Z2700 124),Z6992,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z332 u79 79),Z3868,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1191 32),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z1998 u47 47),Z5998,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2848 117),(R Z7196 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4044 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1366,(R Z4910 u79 79),Z1366,Z1366⟩,⟨(R Z2215 u47 47),Z6350,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7402,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z885,(R Z4314 u91 91),Z885,Z885⟩,⟨(R u32 Z1560 32),Z5155,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2388,(R (R Z6805 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3472,(R (R Z7587 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3725,(R (R Z7845 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1116,(R (R (R Z4744 u14 14) u78 78) u79 79),Z1116,Z1116⟩,⟨(R u4 Z1836 4),Z5691,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3973 u14 14) u78 78) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),(R (R Z4824 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2053,(R Z6077 u104 104),Z2053,Z2053⟩,⟨(R (R Z2911 u104 104) u128 128),Z7246,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4120 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,(R (R Z4959 u79 79) u91 91),Z1469,Z1469⟩,⟨Z2242,(R Z6510 u104 104),Z2242,Z2242⟩,⟨(R (R Z3234 u47 47) u64 64),Z7444,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z943,Z4402,Z943,Z943⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5254,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2467,Z6884,Z2467,Z2467⟩,⟨Z3539,(R Z7661 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,Z7744,(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4565 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1680,(R Z5419 u91 91),Z1680,Z1680⟩,⟨Z2581,Z6922,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z212 65),Z3782,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R (R Z4768 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5778 u114 114),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2763 53),Z7120,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4004 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1305,(R (R Z4861 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2154,Z6206,Z2154,Z2154⟩,⟨(R u57 Z2952 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4186,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1501 32),(R Z5011 u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2282 124),(R Z6666 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3375,Z7490,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R Z7782 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z4654,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1749,(R Z5492 u91 91),Z1749,Z1749⟩,⟨Z2665,Z6960,Z2665,Z2665⟩⟩,⟨⟨(R Z279 u78 78),Z3829,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,(R (R Z4788 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1967,Z5868,Z1967,Z1967⟩,⟨(R u53 Z2820 53),Z7180,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z512,(R (R (R Z4026 u14 14) u78 78) u114 114),Z512,Z512⟩,⟨(R Z1337 u122 122),(R (R Z4888 u14 14) u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2186 u122 122),Z6294,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3037 121),(R (R Z7352 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4254 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),(R Z5049 u79 79),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2362,(R (R Z6747 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3425,Z7541,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,(R Z7819 u104 104),(R u4 Z152 4)⟩,⟨Z1097,Z4717,Z1097,Z1097⟩,⟨Z1814,(R Z5566 u114 114),Z1814,Z1814⟩,⟨(R Z2715 u114 114),Z7004,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3876,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1205,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1205,Z1205⟩,⟨(R u111 Z2018 111),Z6014,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2880 u64 64),Z7216,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4048 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1396,(R Z4919 u79 79),Z1396,Z1396⟩,⟨(R u111 Z2221 111),Z6394,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3180 u64 64),Z7414,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z901,(R Z4330 u91 91),Z901,Z901⟩,⟨Z1564,Z5177,Z1564,Z1564⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6831,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3491,Z7600,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3732,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1120,(R (R (R Z4749 u14 14) u78 78) u79 79),Z1120,Z1120⟩,⟨(R u68 Z1853 68),Z5701,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z7038,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,(R (R Z3978 u14 14) u78 78),Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z4840 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),Z7253,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4129 u91 91),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1473,(R Z4968 u79 79),Z1473,Z1473⟩,⟨Z2247,Z6538,Z2247,Z2247⟩,⟨(R u111 Z3257 111),(R (R Z7452 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z966,Z4418,Z966,Z966⟩,⟨(R u32 Z1607 32),Z5275,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2476 u47 47),(R (R Z6900 u64 64) u128 128),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3547,(R (R Z7681 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3601,(R Z7755 u104 104),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z4574,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1698 65),(R Z5424 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6926 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,(R (R Z4773 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1931,Z5785,Z1931,Z1931⟩,⟨(R u117 Z2787 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z469,(R (R Z4008 u14 14) u78 78),Z469,Z469⟩,⟨Z1314,(R (R Z4866 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2160,Z6218,Z2160,Z2160⟩,⟨(R u57 Z2956 57),Z7299,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u32 Z764 32),Z4198,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1507,(R Z5019 u79 79),Z1507,Z1507⟩,⟨Z2290,Z6674,Z2290,Z2290⟩,⟨Z3384,(R (R Z7500 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3651,(R (R Z7790 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z4672,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1763 u114 114),Z5522,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2670,(R (R Z6970 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z296,Z3835,Z296,Z296⟩,⟨Z1180,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1180,Z1180⟩,⟨(R Z1971 u104 104),Z5966,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2834 117),Z7184,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4030 u14 14) u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1346,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1346,Z1346⟩,⟨Z2191,Z6310,Z2191,Z2191⟩,⟨(R u124 Z3088 124),(R (R Z7369 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5081,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2375 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2375 109),(R u109 Z2375 109)⟩,⟨Z3443,Z7567,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,(R (R Z7826 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1102,(R (R (R Z4734 u14 14) u78 78) u79 79),Z1102,Z1102⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R Z7010 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1215,(R (R Z4814 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2032,Z6034,Z2032,Z2032⟩,⟨(R Z2885 u64 64),Z7228,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4076 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1406 32),(R Z4935 u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 Z2226 111),Z6442,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3204,Z7424,Z3204,Z3204⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z4346 u91 91) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1568,(R Z5211 u91 91),Z1568,Z1568⟩,⟨(R u111 Z2435 111),Z6856,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3505,Z7634,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3749,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1126,Z1126⟩,⟨(R u68 Z1864 68),Z5721,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3985 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R (R Z4845 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2926 57),Z7260,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4142,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1478,(R Z4975 u79 79),Z1478,Z1478⟩,⟨Z2264,(R (R Z6567 u64 64) u128 128),Z2264,Z2264⟩,⟨Z3331,Z7457,Z3331,Z3331⟩⟩,⟨⟨Z970,Z4494,Z970,Z970⟩,⟨(R u32 Z1612 32),Z5296,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2481 111),Z6905,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3566,(R Z7691 u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R (R Z7704 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4526,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1623 32),Z5333,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6910,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z182 1),Z3761,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1134,(R (R Z4759 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u117 Z1900 117),(R Z5739 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z4852 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6146 u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2937 121),Z7273,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z711,(R Z4165 u114 114),Z711,Z711⟩,⟨Z1487,(R Z4995 u79 79),Z1487,Z1487⟩,⟨(R u124 Z2271 124),(R Z6630 u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3352,(R (R Z7473 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7768 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨Z1726,(R Z5453 u91 91),Z1726,Z1726⟩,⟨Z2639,Z6936,Z2639,Z2639⟩⟩,⟨⟨Z251,Z3801,Z251,Z251⟩,⟨Z1163,(R (R Z4779 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1942,Z5813,Z1942,Z1942⟩,⟨(R u53 Z2807 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z490,(R (R Z4013 u14 14) u78 78),Z490,Z490⟩,⟨Z1320,(R (R Z4872 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2166,Z6246,Z2166,Z2166⟩,⟨(R u57 Z3013 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z780 u14 14),Z4228,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1518,(R (R Z5036 u79 79) u114 114),Z1518,Z1518⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6714,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3413,Z7510,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,Z7801,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z4690 u114 114),Z1082,Z1082⟩,⟨Z1782,Z5533,Z1782,Z1782⟩,⟨(R Z2692 u60 60),Z6983,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z317,Z3854,Z317,Z317⟩,⟨Z1186,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z5986,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2845 117),Z7193,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4041 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1362,(R (R Z4900 u14 14) u78 78),Z1362,Z1362⟩,⟨(R Z2212 u47 47),Z6334,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7398,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z877,Z4297,Z877,Z877⟩,⟨(R u32 Z1557 32),Z5139,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u109 Z2382 109),Z6799,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3469,Z7580,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3721,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 Z163 68)⟩,⟨Z1113,(R (R (R Z4740 u14 14) u78 78) u79 79),Z1113,Z1113⟩,⟨(R u4 Z1831 4),Z5676,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R Z7023 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1230 u96 96),(R (R (R Z4820 u14 14) u78 78) u114 114),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2044,Z6058,Z2044,Z2044⟩,⟨(R Z2908 u104 104),Z7239,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4105 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z4954 u79 79) u91 91),Z1447,Z1447⟩,⟨(R u111 Z2234 111),(R (R Z6490 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3211,Z7435,Z3211,Z3211⟩⟩,⟨⟨Z935,Z4374,Z935,Z935⟩,⟨Z1594,Z5234,Z1594,Z1594⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z6877 u64 64) u128 128),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3533,Z7652,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R Z7735 u104 104),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z4538,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5378,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3776,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1143,(R (R Z4764 u14 14) u78 78),Z1143,Z1143⟩,⟨(R u117 Z1909 117),Z5749,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z7098,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z436,(R (R Z3996 u14 14) u78 78),Z436,Z436⟩,⟨Z1299,(R (R Z4857 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2147,Z6174,Z2147,Z2147⟩,⟨(R u121 Z2944 121),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z719,Z4174,Z719,Z719⟩,⟨(R Z1498 u125 125),(R Z5005 u79 79),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2279,(R (R Z6650 u64 64) u128 128),Z2279,Z2279⟩,⟨Z3359,(R (R Z7482 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7777,Z35⟩,⟨(R u53 Z1041 53),Z4614,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1736,(R Z5472 u91 91),Z1736,Z1736⟩,⟨Z2659,(R Z6940 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨Z1172,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1172,Z1172⟩,⟨Z1949,Z5852,Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z7176,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z500,(R (R Z4022 u14 14) u78 78),Z500,Z500⟩,⟨Z1328,(R (R Z4884 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2180,Z6278,Z2180,Z2180⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7337 u104 104),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4238,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1535,(R Z5041 u79 79),Z1535,Z1535⟩,⟨Z2348,Z6734,Z2348,Z2348⟩,⟨Z3420,Z7520,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,(R (R Z7814 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z4706,Z1090,Z1090⟩,⟨Z1797,Z5549,Z1797,Z1797⟩,⟨(R u124 Z2701 124),Z6997,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z333 u79 79),Z3873,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1197 32),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2001 u47 47),Z6002,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2857,Z7197,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4045 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1367,(R Z4912 u79 79),Z1367,Z1367⟩,⟨(R u111 Z2216 111),Z6370,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7409,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z887,(R Z4316 u91 91),Z887,Z887⟩,⟨(R u32 Z1561 32),Z5156,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2391,Z6809,Z2391,Z2391⟩,⟨Z3475,(R (R Z7596 u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3726,(R (R Z7848 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1117,(R (R (R (R Z4745 u14 14) u78 78) u79 79) u114 114),Z1117,Z1117⟩,⟨(R u4 Z1837 4),Z5692,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z3974 u14 14) u78 78) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R (R Z4825 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2055,(R Z6078 u104 104),Z2055,Z2055⟩,⟨(R u57 Z2914 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4122,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,(R (R Z4964 u79 79) u91 91),Z1470,Z1470⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7447 u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z950,Z4405,Z950,Z950⟩,⟨(R (R Z1603 u79 79) u96 96),Z5256,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2469,Z6885,Z2469,Z2469⟩,⟨Z3540,(R (R Z7666 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7747 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R Z4566 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1689 65),(R Z5420 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6923,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z213 65),Z3783,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1154,Z1154⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5781,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2781 117),Z7129,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4005 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1310,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1310,Z1310⟩,⟨Z2155,(R Z6209 u104 104),Z2155,Z2155⟩,⟨(R u57 Z2953 57),Z7295,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z730 u47 47),Z4188,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1502 32),(R Z5014 u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2284 124),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3376,Z7492,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R Z7783 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z4656,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1760,(R Z5493 u91 91),Z1760,Z1760⟩,⟨Z2666,Z6962,Z2666,Z2666⟩⟩,⟨⟨(R Z280 u78 78),Z3830,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,(R (R Z4789 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z7181,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z514,(R (R (R Z4027 u14 14) u78 78) u114 114),Z514,Z514⟩,⟨(R Z1338 u122 122),(R (R (R Z4889 u14 14) u78 78) u114 114),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2187 u122 122),Z6298,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3039 121),(R (R Z7361 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4258,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5053 u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2365,Z6750,Z2365,Z2365⟩,⟨Z3427,Z7542,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R Z7821 u104 104),(R u4 Z153 4)⟩,⟨Z1098,Z4718,Z1098,Z1098⟩,⟨Z1815,Z5568,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7005,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3877,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1209,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1209,Z1209⟩,⟨(R u111 Z2021 111),Z6022,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),Z7220,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4056 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1399 32),(R Z4920 u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2222 111),(R (R Z6398 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3181 u64 64),Z7421,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z911,(R Z4334 u91 91),Z911,Z911⟩,⟨Z1565,Z5186,Z1565,Z1565⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z6838 u64 64) u128 128),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3493,Z7601,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3743,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R (R Z4750 u14 14) u78 78) u79 79),Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z5703,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7042,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3980 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R (R Z4842 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2112 121),Z6102,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2920 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4130 u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1474,(R Z4969 u79 79),Z1474,Z1474⟩,⟨Z2249,(R Z6546 u104 104),Z2249,Z2249⟩,⟨(R (R Z3259 u125 125) u128 128),Z7454,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4477,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1608 32),Z5276,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6901,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3550,(R (R Z7684 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4582,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1700 65),(R Z5429 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2621,Z6928,Z2621,Z2621⟩⟩,⟨⟨Z225,Z3789,Z225,Z225⟩,⟨Z1158,(R (R Z4774 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1935,Z5788,Z1935,Z1935⟩,⟨(R u117 Z2788 117),Z7140,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z476,(R (R Z4009 u14 14) u78 78),Z476,Z476⟩,⟨Z1315,(R (R Z4867 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2161,(R (R Z6230 u64 64) u128 128),Z2161,Z2161⟩,⟨Z2999,Z7300,Z2999,Z2999⟩⟩,⟨⟨(R u32 Z766 32),Z4206,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1509,(R Z5020 u79 79),Z1509,Z1509⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6686 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3385,Z7501,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3671,(R (R Z7793 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4674 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1764 u114 114),Z5525,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2672,Z6973,Z2672,Z2672⟩⟩,⟨⟨Z301,Z3837,Z301,Z301⟩,⟨Z1181,(R (R Z4794 u14 14) u78 78),Z1181,Z1181⟩,⟨(R Z1972 u104 104),Z5970,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2835 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4032 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1347,(R (R Z4894 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2193,Z6314,Z2193,Z2193⟩,⟨(R u124 Z3098 124),(R (R Z7382 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4274,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,(R Z5101 u91 91),Z1553,Z1553⟩,⟨(R u109 Z2376 109),Z6781,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3445,Z7574,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3712,(R (R Z7829 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1103,(R (R (R Z4735 u14 14) u78 78) u79 79),Z1103,Z1103⟩,⟨(R u4 Z1822 4),(R Z5657 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R Z7016 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1218,(R (R Z4815 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2033,Z6038,Z2033,Z2033⟩,⟨Z2892,Z7229,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z577 68),(R Z4080 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u60 60),(R Z4936 u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u111 Z2228 111),(R (R Z6446 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7425,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4350 u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1569,(R Z5212 u91 91),Z1569,Z1569⟩,⟨(R u111 (R u109 Z2438 109) 111),(R (R Z6862 u64 64) u128 128),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3506,(R Z7637 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,⟨Z1127,(R (R Z4754 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1871,(R Z5732 u114 114),Z1871,Z1871⟩,⟨(R (R u117 Z2752 117) u125 125),Z7068,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3986 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R Z4847 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6118,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2927 57),Z7261,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z706,Z4145,Z706,Z706⟩,⟨Z1479,(R Z4977 u79 79),Z1479,Z1479⟩,⟨(R Z2266 u60 60),(R Z6578 u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3337,(R (R Z7460 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z973 4),Z4498,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1614 32),Z5297,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2484 111),Z6906,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3568,(R (R Z7696 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34589 ok34589)
