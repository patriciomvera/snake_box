import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s26878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756694358199435294) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 810734802667208734) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713566560397) (lf 9002812830075578630164) (lf 112713566560397) (lf 112713566560397)) (lf 16846348531)) (node (node (lf 110510650499207) (lf 954875284275494988) (lf 110510650499207) (lf 110510650499207)) (node (lf 11476983951) (lf 1008898683830009896) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229187940496) (lf 101167015591986) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114718399)) (node (node (lf 113810124955787) (lf 92369177608216) (lf 113810124955787) (lf 113810124955787)) (node (lf 106115288703145) (lf 123158187999296) (lf 106115288703145) (lf 106115288703145)) (lf 6510321749) (lf 3277107)) (node (node (lf 10671546503) (lf 92367298560028) (lf 10671546503) (lf 10671546503)) (node (lf 8412634141899923931268) (lf 8559919828922833928200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 3408241))) (node (node (node (lf 1597587) (lf 13087637628) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 7600923336363444011038) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 101166478721066) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134706483601589)) (node (node (lf 7379454313395251101828) (lf 6862873421732043227152) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 102266125123642) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 134154378182736) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3318163)) (node (node (lf 79724190736521) (lf 7600869289869380583448) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001260109995) (lf 13825441870) (lf 138001260109995) (lf 138001260109995)) (lf 1585320401323098192) (lf 3178821)) (node (node (lf 119309428007061) (lf 12885426204) (lf 119309428007061) (lf 119309428007061)) (node (lf 57729796874309) (lf 8560117987306438590472) (lf 57729796874309) (lf 57729796874309)) (lf 7315742763) (lf 3416479))) (node (node (node (lf 10000375941) (lf 12482797626) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 7822230227550390878248) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465229) (lf 1949806) (lf 5436465229) (lf 5436465229)) (lf 1693418338862825528)) (node (node (lf 11476885643) (lf 1144008873016803344) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 7600896326860307644468) (lf 64325255864371) (lf 64325255864371)) (lf 1777753) (lf 3277077)) (node (node (lf 1220629) (lf 7822257240352062128152) (lf 1220629) (lf 1220629)) (node (lf 140200686117051) (lf 927843786141843514) (lf 140200686117051) (lf 140200686117051)) (lf 1892547) (lf 3408207)) (node (node (lf 12550660251) (lf 927853678659469340) (lf 12550660251) (lf 12550660251)) (node (lf 119310502109321) (lf 130851279847436) (lf 119310502109321) (lf 119310502109321)) (lf 8389501005) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 1335420) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 8264979106917989695528) (lf 11611234443) (lf 11611234443)) (node (lf 5436416017) (lf 91270471270436) (lf 5436416017) (lf 5436416017)) (lf 68727732084845)) (node (node (lf 918828891447050372) (lf 7600959357463881646096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 8265096207105371308084) (lf 134702591025301) (lf 134702591025301)) (lf 14564270233) (lf 3440927)) (node (node (lf 117110136283269) (lf 9371900836136794882072) (lf 117110136283269) (lf 117110136283269)) (node (lf 614467) (lf 7822347338732888768584) (lf 614467) (lf 614467)) (lf 15638241477) (lf 3318163)) (node (node (lf 87421510402190) (lf 7822176178857304195102) (lf 87421510402190) (lf 87421510402190)) (node (lf 13893197963) (lf 134149948997646) (lf 13893197963) (lf 13893197963)) (lf 1144045712696983758) (lf 900827138058944536)))) (node (node (node (node (lf 1138821) (lf 927831144039825438) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 109961766567966) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306960662733) (lf 134150351650836) (lf 130306960662733) (lf 130306960662733)) (lf 2007157)) (node (node (lf 84122371432581) (lf 1008919579315667022) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819161231) (lf 918833291573428276) (lf 12819161231) (lf 12819161231)) (node (lf 12544200349672429617172) (lf 127555697705016) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2080992)) (node (node (lf 13892706439) (lf 756688308603781144) (lf 13892706439) (lf 13892706439)) (node (lf 105565532881064) (lf 113263120072776) (lf 105565532881064) (lf 105565532881064)) (lf 6241820749) (lf 3391803)) (node (node (lf 31337759285257) (lf 113261241024540) (lf 31337759285257) (lf 31337759285257)) (node (lf 5302198343) (lf 1114120) (lf 5302198343) (lf 5302198343)) (lf 860233) (lf 3506545))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (node (lf 3825541159) (lf 8265042151815214858270) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758518798) (lf 1458226) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 134706416484532)) (node (node (lf 1006739467) (lf 94567663894544) (lf 1006739467) (lf 1006739467)) (node (lf 102816485367955) (lf 139649520484476) (lf 102816485367955) (lf 102816485367955)) (node (lf 729111) (lf 130857722298476) (lf 729111) (lf 729111)) (lf 3514795)) (node (node (lf 79724123619464) (lf 9371756720948718764056) (lf 79724123619464) (lf 79724123619464)) (node (lf 1126004372998013082) (lf 139652204838996) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101305041) (lf 3408201)) (node (node (lf 972878684850667668) (lf 14227767324) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 99135754527527676485877828) (lf 134149546344456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040960235) (lf 3539325))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 102265856147496) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523123217) (lf 129755526299716) (lf 44535523123217) (lf 44535523123217)) (lf 1693417238545760312)) (node (node (lf 15944059559941) (lf 7527082309176361648144) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638464533) (lf 7379562419573154644020) (lf 31339638464533) (lf 31339638464533)) (lf 5973385241) (lf 3424537)) (node (node (lf 29139004497941) (lf 7379562404179991855128) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 1144016568390221882) (lf 12819325087) (lf 12819325087)) (lf 1925283) (lf 3539279)) (node (node (lf 1279038238836817932) (lf 1144026463994478620) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8560262142083443769540) (lf 8781388846397831544844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 130307833233580) (lf 900827137522073616))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 7527172394363048755240) (lf 15772115115) (lf 15772115115)) (node (lf 114912858316945) (lf 8560118002699601379364) (lf 114912858316945) (lf 114912858316945)) (lf 1711436586065690716)) (node (node (lf 43432789794827) (lf 918817891967795224) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098979476296319124) (lf 105565599039546) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1007691) (lf 3178789)) (node (node (lf 954862087049461892) (lf 94568603435036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 1144024264971616328) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3473761)) (node (node (lf 855771350710796430) (lf 810742501530304542) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928820162629) (lf 91268994875406) (lf 59928820162629) (lf 59928820162629)) (lf 7449944145) (lf 1144021517937393688)))) (node (node (node (node (lf 1138823) (lf 918841537642201128) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 123155906297886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 1343524) (lf 121509793800333) (lf 121509793800333)) (lf 68727329415221)) (node (node (lf 110511187370117) (lf 1144030866671910996) (lf 110511187370117) (lf 110511187370117)) (node (lf 130854635782310) (lf 12886310976) (lf 130854635782310) (lf 130854635782310)) (node (lf 134704738771093) (lf 130854635290686) (lf 134704738771093) (lf 134704738771093)) (lf 1835200)) (node (node (lf 9346855575561) (lf 918828892184739864) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (lf 6241755165) (lf 3211583)) (node (node (lf 84628054252196339615170568) (lf 12080021532) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 13893181639) (lf 6125057697579801018376) (lf 13893181639) (lf 13893181639)) (lf 128108608430249) (lf 3424633))) (node (node (node (lf 4630618117) (lf 927840490224205876) (lf 4630618117) (lf 4630618117)) (node (lf 3825541157) (lf 954849990743326750) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074416656582) (lf 127555697705016) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1040503)) (node (node (lf 5033287691) (lf 79173158928400) (lf 5033287691) (lf 5033287691)) (node (lf 837768498751226002) (lf 112162266251316) (lf 837768498751226002) (lf 837768498751226002)) (lf 1540295949652901910) (lf 3178765)) (node (node (lf 114358941221000) (lf 112160387203096) (lf 114358941221000) (lf 114358941221000)) (node (lf 35738356244511) (lf 7379562422871689527354) (lf 35738356244511) (lf 35738356244511)) (lf 106994141370981130044981282) (lf 3244363)) (node (node (lf 1269787) (lf 102262903357468) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485861384) (lf 78074720927756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846282987) (lf 3441023))) (node (node (node (lf 2617319431) (lf 13826023502) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 113260972589096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750395977) (lf 134154378182736) (lf 53331750395977) (lf 53331750395977)) (lf 8389615675)) (node (node (lf 95117487743115) (lf 109960827043856) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716797751741415444) (lf 864790092823658548) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 729161) (lf 3375389)) (node (node (lf 46732801187861) (lf 8265006119719660945432) (lf 46732801187861) (lf 46732801187861)) (node (lf 1144019871287689374) (lf 7822338327135587500096) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1876069) (lf 3473749)) (node (node (lf 10478164980977407000588) (lf 116556554731548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262142083443769480) (lf 130851279847436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449927759) (lf 107212584484888))) (node (node (node (lf 40133852274697) (lf 1008913531397734458) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125901) (lf 7822338313941447966760) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 8781532974780047196196) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884832141422)) (node (node (lf 113809185431691) (lf 6198817661073102192664) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 1810635) (lf 3326245)) (node (node (lf 2080579607) (lf 954849988058529820) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115943859833552900) (lf 1008922873085821012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 3162467)) (node (node (lf 417827) (lf 927836091842150430) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 90169885884436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 893033) (lf 1335324)))) (node (node (node (node (lf 1204363) (lf 1409059) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 7822257243650597011486) (lf 11342766215) (lf 11342766215)) (node (lf 8117504253868195217548) (lf 1359910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461)) (node (node (lf 110512261177481) (lf 5829855753602429288464) (lf 110512261177481) (lf 110512261177481)) (node (lf 532521) (lf 14228488276) (lf 532521) (lf 532521)) (node (lf 134704470204565) (lf 134153572876356) (lf 134704470204565) (lf 134704470204565)) (lf 3252619)) (node (node (lf 1140957193) (lf 98966247473176) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957843482) (lf 13691224140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 14832804045) (lf 3408193)) (node (node (lf 101715094462613) (lf 927840484519739420) (lf 101715094462613) (lf 101715094462613)) (node (lf 8486430125394151096454) (lf 8560027915313891016712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1049465172316979368) (lf 3187075))) (node (node (node (lf 9463472261) (lf 98966986260532) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 11544100904) (lf 3825541129) (lf 3825541129)) (node (lf 1071970524325265550) (lf 1605700) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139654554599654)) (node (node (lf 13624254603) (lf 92368640737296) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 12080611380) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2023623) (lf 3375377)) (node (node (lf 10403094675) (lf 10201563160) (lf 10403094675) (lf 10403094675)) (node (lf 1432179870104240158) (lf 900822188377571386) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 1876163) (lf 3440973)) (node (node (lf 3959660571) (lf 105561438289948) (lf 3959660571) (lf 3959660571)) (node (lf 128106595147913) (lf 90169349013516) (lf 128106595147913) (lf 128106595147913)) (lf 15772246187) (lf 1597475))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962452104) (lf 139649252048936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750395921) (lf 130857722298476) (lf 53331750395921) (lf 53331750395921)) (lf 17114816699)) (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 7600977391653600460852) (lf 134702322573477) (lf 134702322573477)) (lf 14564368585) (lf 3490077)) (node (node (lf 117110136283283) (lf 918817895189413912) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575609) (lf 8265069192104676802624) (lf 12953575609) (lf 12953575609)) (lf 7852564549) (lf 3424599)) (node (node (lf 1288063580369010710) (lf 92369580261406) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 5302214667) (lf 1163278) (lf 5302214667) (lf 5302214667)) (lf 17114718443) (lf 810731500307120152))) (node (node (node (lf 79791760605869320014209030) (lf 918844288233209928) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062944631225090188) (lf 7822347321140702724136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322191048) (lf 8560118003799113007142) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816759)) (node (node (lf 10671497359) (lf 7379409281792660979736) (lf 10671497359) (lf 10671497359)) (node (lf 3825639449) (lf 109964048269376) (lf 3825639449) (lf 3825639449)) (lf 1663131) (lf 3244331)) (node (node (lf 10268893331) (lf 837761893560287260) (lf 10268893331) (lf 10268893331)) (node (lf 125908377247941) (lf 76974940848136) (lf 125908377247941) (lf 125908377247941)) (lf 15638257863) (lf 3309923)) (node (node (lf 1466531) (lf 7379508364282998194206) (lf 1466531) (lf 1466531)) (node (lf 114912724082885) (lf 130851816718356) (lf 114912724082885) (lf 114912724082885)) (lf 7852679219) (lf 116559171977244))))) (node (node (node (node (node (lf 90119) (lf 10940039198) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 9371756724247253647390) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886871693) (lf 101165002326036) (lf 130305886871693) (lf 130305886871693)) (lf 16577880243)) (node (node (lf 92919001325703) (lf 1008918479804039244) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040419495) (lf 1144006672785571880) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 104465550524466) (lf 1744981) (lf 1744981)) (lf 140204578889919)) (node (node (lf 13892706443) (lf 6862945483724127797272) (lf 13892706443) (lf 13892706443)) (node (lf 106115288703129) (lf 12885917760) (lf 106115288703129) (lf 106115288703129)) (lf 6510321741) (lf 3309875)) (node (node (lf 711652314142883974) (lf 1144006672784883740) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8412670170696942895236) (lf 78074452492296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 139649520787582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 7822284265248361283614) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758551622) (lf 1392682) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 134705544077493)) (node (node (lf 7379454317793297612932) (lf 684626316519211024) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289668610479358230546) (lf 1144026467081896012) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1098999269653250196) (lf 129757942218856) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326211)) (node (node (lf 114908697059469) (lf 7822230218754297856024) (lf 114908697059469) (lf 114908697059469)) (node (lf 855786745484361882) (lf 139651802185806) (lf 855786745484361882) (lf 855786745484361882)) (lf 193520556802136) (lf 3227973)) (node (node (lf 119309428007049) (lf 13422362652) (lf 119309428007049) (lf 119309428007049)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (lf 7449960491) (lf 3441021))) (node (node (node (lf 11074117765) (lf 13087752250) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 8264952085320225423400) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523155985) (lf 1998964) (lf 44535523155985) (lf 44535523155985)) (lf 1693418338862694456)) (node (node (lf 13624500363) (lf 98965710602256) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 8264979113515059462196) (lf 29140480991253) (lf 29140480991253)) (lf 6510288981) (lf 3293461)) (node (node (lf 15944596496403) (lf 8264979098121896673304) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953575583) (lf 8265096210403906191418) (lf 12953575583) (lf 12953575583)) (lf 1892515) (lf 3440975)) (node (node (lf 12550627475) (lf 954875276826345500) (lf 12550627475) (lf 12550627475)) (node (lf 128106595131529) (lf 6125057699778824273932) (lf 128106595131529) (lf 128106595131529)) (lf 130307900154029) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 1015875) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 837761897989619752) (lf 15772000427) (lf 15772000427)) (node (lf 6510223377) (lf 8560036937906308562980) (lf 6510223377) (lf 6510223377)) (lf 14020088513050675347548)) (node (node (lf 918828891648401540) (lf 7600977371862391160848) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 9371900851529957670964) (lf 134702322458773) (lf 134702322458773)) (lf 761931) (lf 3473695)) (node (node (lf 810731505810817156) (lf 1008889887736987672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1614019) (lf 927851482723237960) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3375457)) (node (node (lf 104464276209814) (lf 8264898036627138740254) (lf 104464276209814) (lf 104464276209814)) (node (lf 8634004080183119200394) (lf 6125057700878335901710) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976937) (lf 918841536568459288)))) (node (node (node (node (lf 1204357) (lf 810740302842593320) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 112160789856286) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301325) (lf 9002866873271107174420) (lf 121510062301325) (lf 121510062301325)) (lf 8389566579)) (node (node (lf 92918464454789) (lf 1008922875703066708) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583335) (lf 927840490828185652) (lf 16040583335) (lf 16040583335)) (node (lf 12544308438262711230484) (lf 134152767569976) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2080960)) (node (node (lf 13892837519) (lf 9371702677753190219800) (lf 13892837519) (lf 13892837519)) (node (lf 105565532881048) (lf 116561655005256) (lf 105565532881048) (lf 105565532881048)) (lf 8389369941) (lf 3506491)) (node (node (lf 10330428896601853558792) (lf 116559775957020) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 6912811079) (lf 114358336749576) (lf 6912811079) (lf 6912811079)) (lf 860201) (lf 3252619))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 8265060166213724373022) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967695) (lf 1507384) (lf 131405666967695) (lf 131405666967695)) (lf 134705476960436)) (node (node (lf 2885787659) (lf 810727101253779472) (lf 2885787659) (lf 2885787659)) (node (lf 133603213615283) (lf 102266661453876) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 134156391448686) (lf 974919) (lf 974919)) (lf 3547567)) (node (node (lf 936828446616682632) (lf 102264782405656) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1126002723126591642) (lf 15033401440) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101272273) (lf 3424585)) (node (node (lf 7969822186296669536392) (lf 15033171996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99135164195684672269221896) (lf 8707908112678497615880) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846266603) (lf 3359103))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 105564391079976) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223439) (lf 134153572876356) (lf 6510223439) (lf 6510223439)) (lf 2056315)) (node (node (lf 42333143965709) (lf 9371756716550672252944) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 7527136372163099492404) (lf 64325255864357) (lf 64325255864357)) (lf 6510288969) (lf 3473689)) (node (node (lf 46731190542357) (lf 7527136356769936703512) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 7527172407557188288576) (lf 17114325179) (lf 17114325179)) (lf 1990851) (lf 3375445)) (node (node (lf 10478164980977407000588) (lf 954876376337989660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7969930299079227113608) (lf 91268860657676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307833036972) (lf 918841536031588368))) (node (node (node (lf 22541666164743) (lf 17047249022) (lf 22541666164743) (lf 22541666164743)) (node (lf 8633913990596238000266) (lf 7822320299542938452008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573321) (lf 104464611000356) (lf 123709085573321) (lf 123709085573321)) (lf 14020088513050675347548)) (node (node (lf 43432789794823) (lf 927825091356753944) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002839869819446395028) (lf 109963645616186) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 614427) (lf 3195173)) (node (node (lf 954862087250813060) (lf 10603446300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 46734412161093) (lf 1008918475039309900) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3490145)) (node (node (lf 303139) (lf 11544018974) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 114358739402766) (lf 44535388872717) (lf 44535388872717)) (lf 909417) (lf 92369915805724)))) (node (node (node (node (lf 1204359) (lf 954870334661230632) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 10604216350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 107763145932836) (lf 130305886822541) (lf 130305886822541)) (lf 8389566565)) (node (node (lf 110512261111941) (lf 123158389555296) (lf 110512261111941) (lf 110512261111941)) (node (lf 130853293572238) (lf 13423181896) (lf 130853293572238) (lf 130853293572238)) (node (lf 134705007206597) (lf 134153170223166) (lf 134705007206597) (lf 134705007206597)) (lf 3162371)) (node (node (lf 1140973581) (lf 927836091439497240) (lf 1140973581) (lf 1140973581)) (node (lf 34638576115755) (lf 113263388508236) (lf 34638576115755) (lf 34638576115755)) (lf 8389369885) (lf 3244351)) (node (node (lf 10330573028832560988168) (lf 864790088797028380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15503794375) (lf 6789140484234552836104) (lf 15503794375) (lf 15503794375)) (lf 128108474212521) (lf 3449251))) (node (node (node (lf 2483200005) (lf 954870335466537012) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 9371900839435329765406) (lf 2751766537) (lf 2751766537)) (node (lf 936862535504150670) (lf 130854232637496) (lf 936862535504150670) (lf 936862535504150670)) (lf 974951)) (node (node (lf 9597722763) (lf 6641539514444890226704) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376486105250) (lf 113261777895476) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1777863) (lf 3195149)) (node (node (lf 3422724115) (lf 113259898847256) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956091) (lf 7527136375461634375738) (lf 69823350956091) (lf 69823350956091)) (lf 1892581) (lf 3293515)) (node (node (lf 2080612379) (lf 918839882200645660) (lf 2080612379) (lf 2080612379)) (node (lf 114912455614661) (lf 6051171644292049518604) (lf 114912455614661) (lf 114912455614661)) (lf 16040943819) (lf 3473791))) (node (node (node (lf 2617368583) (lf 14227767331) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468516) (lf 116559507521576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436448841) (lf 129757942218856) (lf 5436448841) (lf 5436448841)) (lf 8523833403)) (node (node (lf 112709673787531) (lf 112159850332176) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 7527172400960118521908) (lf 101716973740197) (lf 101716973740197)) (lf 5973286937) (lf 3391773)) (node (node (lf 83418980840614172431630340) (lf 864774699660869656) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (lf 7047258181) (lf 3490133)) (node (node (lf 1279072873654419468) (lf 1144030862041055260) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8560262142083443753096) (lf 134149814779916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8523735119) (lf 94568200822808))) (node (node (node (lf 40134926016521) (lf 954870336271843392) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 8265060171711282511912) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724066449) (lf 8781587017975575740452) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884832141374)) (node (node (lf 87420906365063) (lf 6641539518842936737816) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953542169) (lf 123157785346106) (lf 35737953542169) (lf 35737953542169)) (lf 2056413) (lf 3162407)) (node (node (lf 1677910023) (lf 86869740339228) (lf 1677910023) (lf 1677910023)) (node (lf 117111747322053) (lf 9371954912317672259668) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535) (lf 3195235)) (node (node (lf 1351843) (lf 1144008873956327454) (lf 1351843) (lf 1351843)) (node (lf 100344827885064449117683724) (lf 1212436) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 893009) (lf 1597468)))) (node (node (node (node (lf 1335435) (lf 1597612) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 8264979101420431556638) (lf 15503532199) (lf 15503532199)) (node (lf 8707800064226900869260) (lf 114360350015526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329300565)) (node (node (lf 110512261243017) (lf 774702708455309328) (lf 110512261243017) (lf 110512261243017)) (node (lf 335889) (lf 15033794656) (lf 335889) (lf 335889)) (node (lf 1098999269854716100) (lf 127557308317776) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3260675)) (node (node (lf 5435957261) (lf 7084360455804573614104) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 139651667968076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 123160135106764) (lf 3440961)) (node (node (lf 101715094462601) (lf 98964368424988) (lf 101715094462601) (lf 101715094462601)) (node (lf 1646665) (lf 8781388844198808289288) (lf 1646665) (lf 1646665)) (lf 128108541313192) (lf 3219847))) (node (node (node (lf 10000343173) (lf 107214464319540) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 98967321215016) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 1704016) (lf 1712209) (lf 1712209)) (lf 7986913337)) (node (node (lf 10403045515) (lf 11543904272) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (lf 1630359) (lf 3522833)) (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (node (lf 1432213955031851066) (lf 9371846811632964010042) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 1876131) (lf 3457357)) (node (node (lf 3959676955) (lf 954873077803057180) (lf 3959676955) (lf 3959676955)) (node (lf 119311039013061) (lf 1146892) (lf 119311039013061) (lf 119311039013061)) (lf 1941613) (lf 878285499884830736))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 7084387486198430908456) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 134156257230956) (lf 5436448785) (lf 5436448785)) (lf 16846315707)) (node (node (lf 112711552835717) (lf 9664692240) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 918833288352202804) (lf 134702322573461) (lf 134702322573461)) (lf 14564368537) (lf 3522845)) (node (node (lf 99516071190661) (lf 927825094444171288) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953567416) (lf 954868682440998976) (lf 12953567416) (lf 12953567416)) (lf 6778560549) (lf 3359067)) (node (node (lf 1288063580369010702) (lf 6862945487022662680606) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 99740291179273090748661770) (lf 114358739402766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452495) (lf 10939990040))) (node (node (node (lf 79791760605869320014209028) (lf 954873085252239432) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 129753983303820) (lf 927833890537193512) (lf 129753983303820) (lf 129753983303820)) (node (lf 941365585509941392) (lf 134151559610406) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114816703)) (node (node (lf 113810124972175) (lf 7526983234382605828120) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362543145) (lf 112163071557696) (lf 4362543145) (lf 4362543145)) (lf 2056347) (lf 3309867)) (node (node (lf 10671562903) (lf 900812289282998300) (lf 10671562903) (lf 10671562903)) (node (lf 117111747289221) (lf 6051162634893771505672) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831) (lf 3342691)) (node (node (lf 10773348921001831055364) (lf 7527082316872943042590) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323595) (lf 90169885884436) (lf 130306155323595) (lf 130306155323595)) (lf 16577896691) (lf 116561319460892))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087522846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 102265185058846) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323589) (lf 9002839851673342902292) (lf 130306155323589) (lf 130306155323589)) (lf 16846315699)) (node (node (lf 110511187370119) (lf 112163273277516) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819193999) (lf 12081004596) (lf 12819193999) (lf 12819193999)) (node (lf 64327135043605) (lf 134152364916786) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443678910)) (node (node (lf 10671480967) (lf 7379454317788934766616) (lf 10671480967) (lf 10671480967)) (node (lf 101716973658265) (lf 139650862661696) (lf 101716973658265) (lf 101716973658265)) (lf 8389402717) (lf 3522869)) (node (node (lf 1253401) (lf 1409052) (lf 1253401) (lf 1253401)) (node (lf 8412670172895966150788) (lf 6051171642093026263048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 3457393))) (node (node (node (lf 872488965) (lf 12080021539) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 864777998195752990) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322785372643846045710) (lf 127554758180906) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 134706416615636)) (node (node (lf 7379454317793767399558) (lf 9371630615761105649680) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289920815357093109794) (lf 113261241401422) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 729159) (lf 130857453863016) (lf 729159) (lf 729159)) (lf 3350935)) (node (node (lf 114908697059465) (lf 8264952076524132401176) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004372998078634) (lf 123159530176596) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 193520556802128) (lf 3342661)) (node (node (lf 828746454143238280) (lf 13690830876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729259970569) (lf 114358336749576) (lf 57729259970569) (lf 57729259970569)) (lf 8255266859) (lf 3473789))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 810740300225347624) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 114362363281476) (lf 53331750412361) (lf 53331750412361)) (lf 13872483031964266987576)) (node (node (lf 1155085) (lf 6862999522521609830416) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 837768495059386420) (lf 64324987412517) (lf 64324987412517)) (lf 5973385289) (lf 3375385)) (node (node (lf 46731190509587) (lf 837753101896597528) (lf 46731190509587) (lf 46731190509587)) (node (lf 17114341567) (lf 9371900854828492554298) (lf 17114341567) (lf 17114341567)) (lf 1990891) (lf 3457359)) (node (node (lf 12550627467) (lf 1008918473160097820) (lf 12550627467) (lf 12550627467)) (node (lf 128107132035209) (lf 7231862344203410636812) (lf 128107132035209) (lf 128107132035209)) (lf 130307497500845) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 1597564) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 9371783751342576058408) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858317001) (lf 97867541135396) (lf 114912858317001) (lf 114912858317001)) (lf 1711436586065756268)) (node (node (lf 1171471) (lf 10200776728) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 1008905280899776564) (lf 828761849185206420) (lf 828761849185206420)) (lf 1007709) (lf 3490079)) (node (node (lf 954846693886673028) (lf 1143997876692549656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630403) (lf 954873080487510088) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3408225)) (node (node (lf 104464276209806) (lf 756691607138664478) (lf 104464276209806) (lf 104464276209806)) (node (lf 1679437) (lf 7231862345302922264590) (lf 1679437) (lf 1679437)) (lf 7449976913) (lf 954870333587488792)))) (node (node (node (node (lf 1335429) (lf 11275624488) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 113260301500446) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323533) (lf 91270471270436) (lf 130306155323533) (lf 130306155323533)) (lf 7852679253)) (node (node (lf 110510650499205) (lf 1008922877850550356) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040386703) (lf 1144013272942362676) (lf 16040386703) (lf 16040386703)) (node (lf 134704738771141) (lf 8707908139066776682552) (lf 134704738771141) (lf 134704738771141)) (lf 17047486656)) (node (node (lf 7600770206283894702214) (lf 11543969816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716906541208) (lf 123158724870216) (lf 101716906541208) (lf 101716906541208)) (lf 6241820701) (lf 3522875)) (node (node (lf 10330573011789929414664) (lf 11543740444) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302181895) (lf 127552476479496) (lf 5302181895) (lf 5302181895)) (lf 7047028777) (lf 3375481))) (node (node (node (lf 1409392645) (lf 918833290969448500) (lf 1409392645) (lf 1409392645)) (node (lf 7046766631) (lf 918821193724297246) (lf 7046766631) (lf 7046766631)) (node (lf 131405532717199) (lf 104465953177656) (lf 131405532717199) (lf 131405532717199)) (lf 2023543)) (node (node (lf 5033271307) (lf 9663905808) (lf 5033271307) (lf 5033271307)) (node (lf 133602810945683) (lf 105565196386356) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 9002947964452679057476) (lf 581655) (lf 581655)) (lf 3178761)) (node (node (lf 114358941237388) (lf 105563317338136) (lf 114358941237388) (lf 114358941237388)) (node (lf 9224227823600260169882) (lf 139653010145376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 123709823844560) (lf 3457353)) (node (node (lf 972878684850667656) (lf 1015836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 99135754527523827993837576) (lf 9003074032256896827400) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906726091) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 13691805772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 109962437656616) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412305) (lf 127557308317776) (lf 53331750412305) (lf 53331750412305)) (lf 8523849851)) (node (node (lf 9887580933094851559428) (lf 102264245534736) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 7600923348458071916596) (lf 64325255864341) (lf 64325255864341)) (lf 794713) (lf 3490073)) (node (node (lf 46732801155093) (lf 7600923333064909127704) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551866527) (lf 7600959383852160712768) (lf 140200551866527) (lf 140200551866527)) (lf 1990819) (lf 3391829)) (node (node (lf 1279072873654468628) (lf 1008919572671741980) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8560226109437932765320) (lf 107761535320076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307430383788) (lf 89619862355984))) (node (node (node (lf 13745036271621) (lf 864793393975787578) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119232770189) (lf 900812292772921384) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858284177) (lf 127554355527716) (lf 114912858284177) (lf 114912858284177)) (lf 1711436585663037532)) (node (node (lf 87420906365067) (lf 83571205439512) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098977826827436180) (lf 112162668904506) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1007643) (lf 3227941)) (node (node (lf 1237015) (lf 918821190502694940) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1144026463994871884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 3514795)) (node (node (lf 319523) (lf 900814494077878302) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 134149948997646) (lf 59928551661581) (lf 59928551661581)) (lf 909393) (lf 11544059932)))) (node (node (node (node (lf 1335431) (lf 1008898686447255592) (lf 1335431) (lf 1335431)) (node (lf 10847144904496058220550) (lf 139648580960286) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629901) (lf 130852890460196) (lf 130306960629901) (lf 130306960629901)) (lf 8389566549)) (node (node (lf 92919001391241) (lf 1144037463741677664) (lf 92919001391241) (lf 92919001391241)) (node (lf 130854635782286) (lf 13691617356) (lf 130854635782286) (lf 130854635782286)) (node (lf 121510330671253) (lf 114362363281476) (lf 121510330671253) (lf 121510330671253)) (lf 3195139)) (node (node (lf 1140973577) (lf 954857689203769368) (lf 1140973577) (lf 1140973577)) (node (lf 67624193450035) (lf 116561923440716) (lf 67624193450035) (lf 67624193450035)) (lf 15101305045) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 900818886352863260) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13490512007) (lf 90169080578056) (lf 13490512007) (lf 13490512007)) (lf 128108541542600) (lf 3473785))) (node (node (node (lf 4630683653) (lf 1008905283517022260) (lf 4630683653) (lf 4630683653)) (node (lf 7046766629) (lf 1008893186271871006) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656526) (lf 134152767569976) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17114783987)) (node (node (lf 10403029131) (lf 86871082516496) (lf 10403029131) (lf 10403029131)) (node (lf 1089970077883973778) (lf 116560312827956) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2023641) (lf 3244301)) (node (node (lf 10109040946669330530323) (lf 116558433779736) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 69823350956063) (lf 7600923351756606799930) (lf 69823350956063) (lf 69823350956063)) (lf 1925349) (lf 3375437)) (node (node (lf 1946378259) (lf 927847081589604380) (lf 1946378259) (lf 1946378259)) (node (lf 110514274869385) (lf 78074720927756) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787) (lf 3506559))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 123156577386536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388905489) (lf 130857453863016) (lf 44535388905489) (lf 44535388905489)) (lf 17114816755)) (node (node (lf 112711552835723) (lf 113259361976336) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 900818889842688052) (lf 101716973740181) (lf 101716973740181)) (lf 729113) (lf 3440925)) (node (node (lf 99516071190675) (lf 7822320290746845429784) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592313) (lf 918839885421969472) (lf 4362592313) (lf 4362592313)) (lf 7047258149) (lf 3539285)) (node (node (lf 1302559) (lf 139646433460252) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 8707800028486463782924) (lf 1663051) (lf 1663051)) (lf 69826438324303) (lf 107213927677976))) (node (node (node (lf 40134926082057) (lf 1008913531800387648) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119165653132) (lf 918826691282436136) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085556881) (lf 9002947946860493013028) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884832075838)) (node (node (lf 9731956871) (lf 86871619387416) (lf 9731956871) (lf 9731956871)) (node (lf 4362543157) (lf 12483264570) (lf 4362543157) (lf 4362543157)) (lf 1810587) (lf 3227943)) (node (node (lf 2080563219) (lf 810740295393411100) (lf 2080563219) (lf 2080563219)) (node (lf 112713432342661) (lf 1144030862041382996) (lf 112713432342661) (lf 112713432342661)) (lf 16040927463) (lf 3228003)) (node (node (lf 1368227) (lf 98966650126366) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 127553281785876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 860241) (lf 109964249595932)))) (node (node (node (node (lf 1597579) (lf 112163273670732) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 9371783745845017919518) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132620) (lf 130853024677926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329300533)) (node (node (lf 6198790635083801870468) (lf 6641512492847125954576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 532497) (lf 1409148) (lf 532497) (lf 532497)) (node (lf 990910679573102740) (lf 129756331606096) (lf 990910679573102740) (lf 990910679573102740)) (lf 3285391)) (node (node (lf 5435957257) (lf 7379508360984463310872) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 116562057658446) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 3506497)) (node (node (lf 101715094446217) (lf 1144013269854748700) (lf 101715094446217) (lf 101715094446217)) (node (lf 40136939708425) (lf 91268592222216) (lf 40136939708425) (lf 40136939708425)) (lf 128108407095464) (lf 3375485))) (node (node (node (lf 11074084997) (lf 12482723875) (lf 11074084997) (lf 11074084997)) (node (lf 7046766601) (lf 7379508369780556333096) (lf 7046766601) (lf 7046766601)) (node (lf 44535523156041) (lf 1900648) (lf 44535523156041) (lf 44535523156041)) (lf 7852597305)) (node (node (lf 11476787339) (lf 927836090902626320) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 7084387492795500675124) (lf 31339638579237) (lf 31339638579237)) (lf 2023575) (lf 3391763)) (node (node (lf 12013723795) (lf 7379535382582227583000) (lf 12013723795) (lf 12013723795)) (node (lf 12953575611) (lf 918836586887086138) (lf 12953575611) (lf 12953575611)) (lf 1925351) (lf 3490125)) (node (node (lf 10671579283) (lf 109959484866588) (lf 10671579283) (lf 10671579283)) (node (lf 128107132035269) (lf 114358605185036) (lf 128107132035269) (lf 128107132035269)) (lf 8389501035) (lf 810737552788455440))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (node (lf 1342130965958639626) (lf 7379535391378320605224) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6510223433) (lf 134156391448686) (lf 6510223433) (lf 6510223433)) (lf 16846250171)) (node (node (lf 918813498284261508) (lf 139647641436176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 9371864822732938641460) (lf 101716973625493) (lf 101716973625493)) (lf 15101272265) (lf 3359007)) (node (node (lf 117108257235077) (lf 8265096191712208519192) (lf 117108257235077) (lf 117108257235077)) (node (lf 1597507) (lf 7600977402648716738632) (lf 1597507) (lf 1597507)) (lf 15906709733) (lf 3391835)) (node (node (lf 1288063580368977934) (lf 7379454321087469649950) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 13893214411) (lf 127552879132686) (lf 13893214411) (lf 13893214411)) (lf 17114718439) (lf 13087473688))) (node (node (node (lf 84122371432583) (lf 1008916280780783688) (lf 84122371432583) (lf 84122371432583)) (node (lf 129753983254668) (lf 8265096200508301541416) (lf 129753983254668) (lf 129753983254668)) (node (lf 1008921229322190992) (lf 9002947947960004640806) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783983)) (node (node (lf 13892722831) (lf 7600770210677578252312) (lf 13892722831) (lf 13892722831)) (node (lf 4362543129) (lf 113262583201856) (lf 4362543129) (lf 4362543129)) (lf 137453719077018) (lf 3178801)) (node (node (lf 10268893319) (lf 918826688060915740) (lf 10268893319) (lf 10268893319)) (node (lf 8412670172896167502018) (lf 76974940848136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 7600869293167915466782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 9002776801278559600660) (lf 114912724082829) (lf 114912724082829)) (lf 16846332147) (lf 13087244316))))) (node (node (node (node (node (lf 1106053) (lf 878304192522305566) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 105563719991326) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 104463537258516) (lf 114912724033677) (lf 114912724033677)) (lf 1126035163149394098)) (node (node (lf 110512261111943) (lf 1144026468625399884) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 900818893063913524) (lf 16040419471) (lf 16040419471)) (node (lf 12544308438262711230532) (lf 104465953177656) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 17114603713)) (node (node (lf 113810124955783) (lf 8264898033328603856920) (lf 113810124955783) (lf 113810124955783)) (node (lf 106115288604825) (lf 112163608428616) (lf 106115288604825) (lf 106115288604825)) (lf 6510321693) (lf 3359035)) (node (node (lf 31337759301641) (lf 112161729380380) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630279) (lf 78074452492296) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3482023))) (node (node (node (lf 1409359877) (lf 12080930868) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 7822320294045380313118) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920481182758551566) (lf 101167015591986) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 134706416615604)) (node (node (lf 7379454317793767399556) (lf 711647907975233552) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11289920812058490978322) (lf 1144030865128407124) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 134155988795496) (lf 974937) (lf 974937)) (lf 3482023)) (node (node (lf 114908697043081) (lf 810731504132325400) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004372998078618) (lf 14228095060) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 193520556769360) (lf 3375433)) (node (node (lf 972861642219094152) (lf 13825064988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874249) (lf 127552476479496) (lf 57729796874249) (lf 57729796874249)) (lf 7181262891) (lf 3506557))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 9371756729744811786280) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465225) (lf 127556503011396) (lf 5436465225) (lf 5436465225)) (lf 1693418338057388088)) (node (node (lf 15944059559947) (lf 7379508356586416799760) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412501) (lf 9371783757939645825076) (lf 64324987412501) (lf 64324987412501)) (lf 729173) (lf 3408153)) (node (node (lf 15944596496389) (lf 9371783742546483036184) (lf 15944596496389) (lf 15944596496389)) (node (lf 140200686117023) (lf 1008908579434659898) (lf 140200686117023) (lf 140200686117023)) (lf 1925315) (lf 3490127)) (node (node (lf 837756402512576650) (lf 112158508154908) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128107668906121) (lf 8560027917512914272268) (lf 128107668906121) (lf 128107668906121)) (lf 130307833233612) (lf 878307490117713936))) (node (node (node (lf 7305658333200028598407) (lf 17046683683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 7527136365566029725736) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573325) (lf 101166076067876) (lf 123709085573325) (lf 123709085573325)) (lf 1711436586065756252)) (node (node (lf 43432789811215) (lf 864774695634042904) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296319140) (lf 1144013269855338548) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 761883) (lf 3522847)) (node (node (lf 954862087250813074) (lf 756691601501437980) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1663171) (lf 9371900862525073948744) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3440993)) (node (node (lf 104464276177038) (lf 9371702681051725103134) (lf 104464276177038) (lf 104464276177038)) (node (lf 59928551710733) (lf 8781388847497343172622) (lf 59928551710733) (lf 59928551710733)) (lf 909421) (lf 107212585271320)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 116558836432926) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306960629957) (lf 93469494558756) (lf 130306960629957) (lf 130306960629957)) (lf 68727329415253)) (node (node (lf 92919001325701) (lf 116561319788628) (lf 92919001325701) (lf 92919001325701)) (node (lf 104465014505614) (lf 12483657786) (lf 104465014505614) (lf 104465014505614)) (node (lf 119311307415701) (lf 127556100358206) (lf 119311307415701) (lf 119311307415701)) (lf 17047486656)) (node (node (lf 1187857) (lf 900814493675225112) (lf 1187857) (lf 1187857)) (node (lf 105565532782744) (lf 13422788680) (lf 105565532782744) (lf 105565532782744)) (lf 8389369933) (lf 3162431)) (node (node (lf 10330573028832560988180) (lf 139649520484380) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 6912794631) (lf 134149546344456) (lf 6912794631) (lf 6912794631)) (lf 7047028777) (lf 3408249))) (node (node (node (lf 2483134469) (lf 918841538447507508) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 927828392979054622) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 114361557975096) (lf 131405532684431) (lf 131405532684431)) (lf 974963)) (node (node (lf 2885804043) (lf 837748699420655632) (lf 2885804043) (lf 2885804043)) (node (lf 133603213598867) (lf 109963242962996) (lf 133603213598867) (lf 133603213598867)) (lf 974871) (lf 3211529)) (node (node (lf 114358941237384) (lf 109961363914776) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564735) (lf 17046683772) (lf 1564735) (lf 1564735)) (lf 876647) (lf 3490121)) (node (node (lf 972878684850651272) (lf 17046683676) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 99135754527527676485877768) (lf 9003083039456151584776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726059) (lf 3408255))) (node (node (node (lf 1006706695) (lf 13825761358) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 112161460944936) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465169) (lf 129756331606096) (lf 5436465169) (lf 5436465169)) (lf 8389615723)) (node (node (lf 9887797105876965343236) (lf 105562780467216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987297813) (lf 7822284277342989189172) (lf 64324987297813) (lf 64324987297813)) (lf 6510288921) (lf 3522841)) (node (node (lf 46731190509573) (lf 7822284261949826400280) (lf 46731190509573) (lf 46731190509573)) (node (lf 17114325151) (lf 7600977398250670227520) (lf 17114325151) (lf 17114325151)) (lf 8929278100447367282850) (lf 3424597)) (node (node (lf 1279072873654468620) (lf 113258019799068) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8560262138234951729288) (lf 114358605185036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999) (lf 107212048400400))) (node (node (node (lf 22541666230281) (lf 878307492936286266) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125925) (lf 9371846801737359360040) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573265) (lf 134151425392676) (lf 123709085573265) (lf 123709085573265)) (lf 2089087)) (node (node (lf 9731956875) (lf 1143997876691763224) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296204436) (lf 113262180548666) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1558312547454107674) (lf 3260709)) (node (node (lf 1677910035) (lf 927828389891653660) (lf 1677910035) (lf 1677910035)) (node (lf 97926681115941660810297348) (lf 9371900865823608832078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3539297)) (node (node (lf 352291) (lf 918828892587393054) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947140) (lf 9002947934765865107470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315726417) (lf 98966985670684)))) (node (node (node (node (lf 1597575) (lf 107213659013160) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 7084387480700872769566) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132676) (lf 134151425392676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566517)) (node (node (lf 110511187435657) (lf 139651063988348) (lf 110511187435657) (lf 110511187435657)) (node (lf 130854635749518) (lf 13825835086) (lf 130854635749518) (lf 130854635749518)) (node (lf 134705007206549) (lf 127556503011396) (lf 134705007206549) (lf 134705007206549)) (lf 3227907)) (node (node (lf 5435957263) (lf 1144008873553674264) (lf 5435957263) (lf 5435957263)) (node (lf 11585104751532957909018) (lf 123158993305676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15101305037) (lf 3375425)) (node (node (lf 84122774184073) (lf 918833285130780700) (lf 84122774184073) (lf 84122774184073)) (node (lf 13893165191) (lf 7231862342004387381256) (lf 13893165191) (lf 13893165191)) (lf 128108541542568) (lf 3506553))) (node (node (node (lf 4630814725) (lf 1008913530995081268) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 1144001175227432990) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071971074416623758) (lf 1556542) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114783975)) (node (node (lf 11476770955) (lf 7084261372214724771856) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 123157382692916) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1777815) (lf 3293453)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705567) (lf 7822284280641524072506) (lf 69823216705567) (lf 69823216705567)) (lf 1990885) (lf 3391821)) (node (node (lf 1946378251) (lf 954868679756480540) (lf 1946378251) (lf 1946378251)) (node (lf 128107132035271) (lf 7674485122781442850828) (lf 128107132035271) (lf 128107132035271)) (lf 16846250155) (lf 3539327))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 11275305000) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510223437) (lf 134155988795496) (lf 6510223437) (lf 6510223437)) (lf 17114816747)) (node (node (lf 95117487743109) (lf 116557896908816) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025331) (lf 9371846808334429126708) (lf 134702591025331) (lf 134702591025331)) (lf 15101272277) (lf 3473693)) (node (node (lf 117108257235091) (lf 900803496679899160) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028280) (lf 7822347334334842257472) (lf 175926223028280) (lf 175926223028280)) (lf 7315693605) (lf 3359063)) (node (node (lf 1288046537603203086) (lf 6641584558137745408030) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 5302231115) (lf 90169483231246) (lf 5302231115) (lf 5302231115)) (lf 140203773485263) (lf 810731499300347928))) (node (node (node (lf 79791760605864921497911300) (lf 107215269625920) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129753983303844) (lf 9371864816135868874792) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085524113) (lf 8707908128071660404772) (lf 123709085524113) (lf 123709085524113)) (lf 1720444884563640382)) (node (node (lf 113809185431687) (lf 7084261376612771282968) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639465) (lf 139650460008506) (lf 3825639465) (lf 3825639465)) (lf 2056395) (lf 3162411)) (node (node (lf 2080563207) (lf 11274616860) (lf 2080563207) (lf 2080563207)) (node (lf 117111478853765) (lf 5239505895649074839560) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 3260771)) (node (node (lf 1400995) (lf 6862999530218191224862) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114897932) (lf 129752305074196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1657385143260479568) (lf 112163272884252)))) (node (node (node (node (lf 1335443) (lf 116561320181844) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 7527136360068471586846) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 134151559610406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329169461)) (node (node (lf 7379382255801213173892) (lf 83572547584016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 167130062716944) (lf 17047060606) (lf 167130062716944) (lf 167130062716944)) (node (lf 1098999269854716052) (lf 130855843250256) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3293443)) (node (node (lf 10035389073414974177288) (lf 7527082313574408159256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001528610987) (lf 123159127523406) (lf 138001528610987) (lf 138001528610987)) (lf 1585320401323098192) (lf 3547567)) (node (node (lf 119307280490633) (lf 12482723868) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729259986953) (lf 8560036922513145774088) (lf 57729259986953) (lf 57729259986953)) (lf 7315742795) (lf 3391869))) (node (node (node (lf 13221568645) (lf 12483584058) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 7600869298665473605672) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412365) (lf 1933420) (lf 53331750412365) (lf 53331750412365)) (lf 1693418338862825560)) (node (node (lf 13624270987) (lf 94567664680976) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 7527109350565335220276) (lf 31339638579221) (lf 31339638579221)) (lf 135254427353238) (lf 3178773)) (node (node (lf 801725406134829203) (lf 7527109335172172431384) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106115691405471) (lf 9371864826031473524794) (lf 106115691405471) (lf 106115691405471)) (lf 1990887) (lf 3359055)) (node (node (lf 10671579275) (lf 1144024264971190300) (lf 10671579275) (lf 10671579275)) (node (lf 114912455598217) (lf 129751768203276) (lf 114912455598217) (lf 114912455598217)) (lf 8389501029) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 1015843) (lf 11208351879) (lf 11208351879)) (node (lf 12550774955) (lf 7527109343968265453608) (lf 12550774955) (lf 12550774955)) (node (lf 53331750363153) (lf 6789149506826970382372) (lf 53331750363153) (lf 53331750363153)) (lf 1144052310303654074)) (node (node (lf 918828891648401546) (lf 7527172381168909221904) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025317) (lf 927840487606960180) (lf 134702591025317) (lf 134702591025317)) (lf 15101272217) (lf 3408159)) (node (node (lf 117110136316053) (lf 954846692208443416) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 918844283468480584) (lf 565315) (lf 565315)) (lf 16443580645) (lf 3490139)) (node (node (lf 105014032031887) (lf 7527028273677414498334) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758980235) (lf 130851414065166) (lf 13758980235) (lf 13758980235)) (lf 17114718415) (lf 864780748853870616))) (node (node (node (lf 92918464454791) (lf 109964250021960) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819194023) (lf 9371900844932887904296) (lf 12819194023) (lf 12819194023)) (node (lf 1008921229322158224) (lf 9002947950159027896362) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783935)) (node (node (lf 10671480971) (lf 9371657641756916432920) (lf 10671480971) (lf 10671480971)) (node (lf 3825541145) (lf 116561118134336) (lf 3825541145) (lf 3825541145)) (lf 1810525) (lf 3162419)) (node (node (lf 10671546515) (lf 1008898681950502940) (lf 10671546515) (lf 10671546515)) (node (lf 7822338331541218279556) (lf 7231754255613330292744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 3375473)) (node (node (lf 10773348927598900822020) (lf 8264952079822667284510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 97866467393556) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515) (lf 139651063988252))))))
set_option maxRecDepth 524288 in
private def p26878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37a66f4879e9a6f0cc40b883571a6e3582707cd630e31383628981491ae235f40c74e0b8ca6382619b83249c0f1354289814b0c2a38162458e039b9e190a700c64d1bed37fe0a58dd89bfb37e41748dfb8c42188c2a74df982c205640114df78c2e350a6fac0711be716241d74df1837235c26f7c0cb039534f62668cb90c3234f26d8c5050c9a36c26f6c50b0e9937ae0a8850d0c3235126f4c7a10f1d356630b8d589bcf1b643b687a68e9b193431884c70c2a1d326f2c6511bc7185c3334de19b4a18fa192c32503b1377e2cd8c3c9bbb136c0d44ddb89e613d41934dd98c2a122a6ebc51309aa18546bc4dd5828207326e9c4db1b19361e0728d868da71e8436981cc9ba3025c66d474d89161d343a987a10eda1e3c3d787a70c7e19c42f186629b9f335c3c74dcd811201f40114dcb8ca2356a6a6c6311a99350e26685051a8537261a2835a8e131e843844dc78f1e190a6e2cd690f191d5e3d687570961370e31a86370a9d37062f586469b7f1ecc3a2c7870e8932de65b84eb039d36f603881929b77052c0c74bbf81962efa6dcc303034936de30b86429b6b13346d9c5070a4536c63398d6b9ad6148a6d7c34d0bd136b60af849e9b5713446d4c5890c8d147e265845d0a3d369e05c80229b4b12ac1d74d7182920732698c1b30c9a0cdc0e68d311ae1368e19f85e89af7141c6b2471d8b9e0a5236ec7170e3a1eb43b686dd0ed635ec0ec4da19aca05c43b781d90dcf1c7c3734d9f9856310c1658c109b3b145c23a852c9b37141c2678d65031e36663b38d978f261b226cac7a10f3e19a26c9cd3903b136461a485e89a5f0d246974d759aea1b726c7c6570caa153a303c6550c0d363628c849e9b170dcc24d4d89839e361e06281289b0b1db43b54d8382760ac26c0c1b9039935fe0e68d7d9a7e1b1a699c1b302e234cc0ec46c58d8a063a053c1711ac102960528007014d35ee25485228bb317642ee854e9af3052c6a24d778ca2199a6bac7ad0ec535ce29187630f5a35c636e87ab1a8d35be3d3876d0db207326b6c1bf01da07826a4c4c91a91352e6a5874c9ad71d8c6b4c7ad0f5531262d98c489acf04440e54d59839a356436c4d65899e148a6b1c7a10f3d358619881bb03b1357e3d1874f091535763b28cb89ab71d4c6acc76d0f4e199a6abc0cb0b822efa6aac74d1aa71e84394474f8f261d3a6a8c4c31a9f122c66c8cb89a9b193469a86730f3e352e3d087ae9a93122c0c7874d0f421b1a6a3c1d9095e19ca6a2c48b0e9e1e4c36a81cc9a87199c2918ccb99961e7a372c76d0dc9350666681cc9a7f1e843694d3d8c8634ee3b5876d0f2d34e61ab8d378dba1eb438b4d358c9a199a699c1cd0dba34c63d686d09a5f05ec2f44d2d837e078a0fdc03703f534ae28c837309391bce17e84d503250f861f08cc08b0701dc37987990d5916062c18581097d01960fa858300c934a63cb8d278eda1b32692c6ff0dd1038e2b580e29a4715ec68540e3893218aa06fc0df0012038a68ec1f91a3934862b586269a3f017425f4d1d82760b6c67c4d1b815e0972377c6c10efa1bba68cc515093d345e0fc82d70bfe0ad220accfb0dd1100e201841509f9104620884fc9a2b0e540114d1386be12141b74d11866227d2658c1f91961343e09d81689a1b02a408980cc9a1715742cb406580ca087a2d9c0490b6534260e281c30045341e19e83228d671e6c35946938d260012682c1c3064d1a5634a80048b9315a42e4438586c6104c1c24d03881e0ffc27e46bf8d7e1bfe3cc86fe8d9f064c355c6ab0d9d340627b841c99ff0d8c1c24cfd80ca12fa67dc7990de51dee0f9804b0ade084237ac5750b2d1a6634c86f48d4b14c4352877a8afb0d94030842f0afa0e62380c5c70b5616b427e46f782660a8a34ec69d0e011ac621086b08d870d8c025856f07011a860a986a10d8510863cc86f688371084278841a8d6f1d8435b47238f161c8a67cc5ff056d1bb63c586ec8067155c01981fe8eeb1a643ba85308b9b145426b852c8b97172c29a85cc842b07bc029821496bb1eb436e48e38ac21652470c8e108c2114c47148e196ba238c22088e096bb116c2278b5c99ef0bec17e890099eb0bfc49648e391c6111c46f43d380a20f4a679c25704a2158c2ca4cf1818613f2354c5ff0abe1892353c5890b1627720c8c7950f2e1a9c354872d0d9a0ebc256819099df1e54676c7870e5933ae26e84770a5916762c489f88b371674299859a99d3135c25f4ce7845a088c5cc4ce588ce338e1ee843286570cac670c65d0cb6153a66fc1bf00450f4e2b98216879b0f4c25983cc8b670d8c24c856b070916c62d985b109f9337627081aa99b713840d64cd98eca335e3d0874c99ab072c669c74f0f261b52668c5070396333e2908ccd8da6332e3d08764999317045954cc7897e19e427e4683897e1a0c27e47478d521d1a662c39107ba11942194cc384be0a52660c39108d610ca362c6dd0f5a1b1265fc1bb0ca6076c192c6730dca1db43da41af83720c5a0d2c1af096e0692191c32509f60c8a65ec17f037a07a265dc2050b26094a651c55f0b2917a60e081e28bcb17a42f28ca29973130c2808522996f140c22c83f0996b118c26785269967133c28f40b9816a02e427e4cb182760ad25e2c1eb03f52dfe5e2802f00522dfa5e2cbc5004a2e5a657c04101b9) (q (ReplayFast.packedGroup 6 0x36fc3384f0b8f420962784c4af1d093c1e1c480e71daa1cac1d74f0587ea3c0e27486629e03142c0a6861f09153b4e269860909460da41d88ed307553bfe062841e9dfb0fd439d86d69df7015404f4ef98c9a3bae3188eea9def027c77ac01302c53bce3a286e29c4f18247134ef18c9a19c2777c2f9031e3bb625786429dd7174c33843f18a2234fc39881cb09d60fc2774c4e90ce13b9e13383289dcb1ebc6b18e989cc3135417c8e609dc71934770c6310ce13b7e0e081e89dbb00ec04f4edb8032058a76cc55f19463b5e29f86249aab35542434ed58dc21d0c7444ed3895a18f40c94ed1895a0eaa767c6531cab18c433945b18c123952216c5b1085a0f8a766c39108653b2e1ef84189d9318c46d84ec7807e0dfa762c6151bc316246f043e1895618fa078c0f107c13b0e289814b19aa37fa760c0fd025d3afe0b881b303ad3af65ae87630a453aee2808615197233642434eb98a0e148c0d987631d6f2d740eb4ea18e761d423c4c5010c323a82365c50906d61b2c2444747884617dc3a387889aa70ea46a983ee9d6b3a9c3424eb3871237ca758c17f00453abe3188ead8c9a19ca755c4f908713aa670e86669d4f173c2144ea58f46199a751c56b0701371e6e784868c570f7421846298c5614dc3144d4989921854285848b1a92335c2578dc69d43148466c848a9d3f05fc09f4e9d89461b0c17747598d3e1d6274dc561070138f66cb873709aa38f46dd4e998a2635da719ce330c7d3a5e2e085f69d2b16241d84e798e6e35e470b83690c12128a72fc5b504d5391e69d85269c6712ac1d44e178b1219226bcc72b0e6e16241d484ab0c8d35c61eb84229aa334fc3b64d318a0e32ca68dc3ef09d219a267ac04907010fee1fd84fc99cf174c2114cbf87220f223d6c1411b191e8601d803f09391e6e02d84be8f3305042504793832a1cd23c8c4db1cf11e2e2828e5e8f0f1434719477d8a2634c23bcc50d1af1064626981908eef06ec70b47738376391a3b8c5011aa11db62898d708ec30cdc65f41fb8ab607ea3afc1ed1a351d7617d8cf48e3f08ac67346f783e21bda1e9c22f07a500ce0f58032854f07c415342a583e20a92151c1f1054509760f7825c86db0d7c1b6436f86be0dba1b8c35f06e107fe0f581fe83fb07ac0fe470d8e3e1c32382c71f0e0913be3b684ee8db31db436c472f8eda1cba34bc78b0d2d1cce3cd87328d2b1e6c34a46eb8f361baa39dc7870e7512c63c984b08e6f1e4c3c846bd8f421af209ac7a102691cc63d087368e4b1eb439847078f5a1c1a38ac7150e490f6e3b083da8d831df4360475b8f321d6a349c7990d251c3e3cc870e8a631ddc298475b8ee214c23acc7790a611cce3b9853089df1d7c27747318eb613ba35ec75d09dd12c63ac84b087b71ccc1ed46a38e620f6a09ac6bd0269001635180048d371a6c00246978d2e0012704c65303763822749c573042f07b410b4e918abe189a6c5c4d90a32362a747c17b03c539362708e4c9b0707e46c14cf983f233e2109c1f3042508460f9821086fb0d8c1be438386c60e0a10fc1f5043d0f8e1b383e286ff0d8c1bf4e8d816a32ba1c0c36307010e661b2839884d707dc13542b783f20ada15cc1f905710ad60fc82b4856307e415842b383f20aca73bc4dd1ced181e31a86069d1705e40d34e8983ae3a1e27584249d0b133c0c98d9919651b3e367876e9d0737143214e818abe189473fc53f0b2d39f6282864d0c62397a1d6c58f075939ee16682cf18cd39e60d481ad02ae3732366c61f0d9939de28b84710a591dae2e0876a9ceb144c6af4e738a263602736c61f1cd939c63d3873d8eda1cf2366c5130d99399e39f87a69aa7354c39b4d5f836607323b5c5cf0bed1cb632685130ccd1b3633381511abd1b2e6aa83a88d9335943b587670eda1e4c3cb86c91c9d0eb603a84d505fe399c25784ab03261b2c36687870eda1cb43cb83ad0c9239be1b48609093519166e7864481e703b407980229bff13542898dfe9c9f135417f80750b1e393a736c5131c6539ae0bd8dae9cbf133472f4e698ca2350a70bc1711c2d399e26a82ff0b1e399432384ad0f2a1e5c3c3876d0e5a1b341d6818b06d2050424e4e6589aa0bfc03a858f1cc7064c69486469cc318c432685130c2e397e321878f0f3f1e843cf86669cbb1e3c31f4e5b82e2076272cc50d0296360272bc4451c7139560a0849e9ca705040d4472b8f261caa728c76f1b021b6e38f86da9c9f38f40c94e4d82f6025c0d34e4b8c8e1e343d5c7ad0f5619ca724cd3b0c8d35ce283865303720cdc6b984a9094e0c925dec0cb1779391e2668653066e35ca722c0c507e9390e0ca87269c83052428686191a9138fe286814b1a9138f625786469c77143470a4e3987120eba6f7c5111bdd38de3c887930f0535162868d449c6b05440e64e3382a2351234fc0050ec21a7a6d0c50703663682718c171031d38be0e28e2d87be13f2715c06f032538a645d80cb1529389e0a0848a9c4b050406281ca9c47138404b8131025e02cc070804500820f2c710c4bb034d387e67686ca8ea703f4660473f8eda1d4a35dc71f0d7506563d6873e83170654254818a8eff35a43bf4e1d89da13940e64e1b858e073270cc4c702a21864286848a8f0b1e1c3c24dbb899236ea70bc6510c62382270ac14b0399384e69a8e118c86) (ReplayFast.packedGroup 6 0x642825c50f2095413e27484228323246455c8abb0c6206445598ef920a21ec4287904ea0a739dc557419189aa135c28a85cd087611bc23588c3155e01c42c48dab03221e540a08ced093a0da41d850518c623be482587b1209f2ac439b8e771b562aba826c1e709f212ec21c504b8c9a170426b85150b9a10ec1eb8ef90f5e1cc46b183ef1cde198a3dac3d70ba60fd43da8670a087135c28a90410bfe32c482150498aca189a32dd01b0382196a823c4d70a2a40fe24d903f093d196e12f8fb90646196c15a504586022ada821c6270ad61272820c49f093604ec81fc04902c540f627984f5065140ee12f8276a073162461e4dc58c9a190c6e28670a05740ac07944558196115408f503788fe11f481ac4d91a5540ce2d683e2a06313641e845db8bb607f2815c34301f23ff40f2902b096e13d4817c041008a1272816c07f01ea04a2079d01b01e53c461948f11064503ce0798cdfa036079c0f2818119bd40ae80d8ffd01f206040f28129037e022c011502981de03d40115027811601fc01146aba04e1aac1808ab8a04f40a481386ab06020bc46a4814b132140a618086ab15690e7e2288505099e3a141cf8756a04f0c0435583071231409632987aaa04707040f2501d896e12ec1e7501382e23e9a7f1c39701ee10ca702c9fb087e27f220ac3011321085e2aa8bc5082a085a355d013060e38147e6901d1fc61864280814d0916335c3c787550d563bba810c00b05693f8e1838fe311c9407e6148bf30586304280ecfe31351406e0de817f03c51dc630f87709a9f14046a7436d8bb60db274fc1bd1d3d406619f81e4a02f05fc6d150158c8637a433650139fc638144d5501182e2382a7ffc25f04f53f8e7f1830706023ffc314895f1885403e3b28d7aa01b0f5c213500b898e37aa804c25f0645401e0e182b4a00b05c44fa4fff82922fca7f4c60505693ac60c08eb099cf114c1eb838919cd3ece07c81e49c0b3ffc7f483071f6624d417886190a1a054426386871f7e38124aac4c709a225527ffcfb3060e23927d9cfff1f663fa2801c17112d53ece1788687135205347d990018c6226ba7d9cfb313593ffe7f481491fc62fca7fec3431ff703e40f34ff98b1228227fbc34303cd380e30a8e029feb162456b4645898e19142454ff38366396a7f8c7370c8d3fb62e08fec9fdf032c28881ce9fdb19443344fe986023fa455a4feb821607927f4c687060e0c04178899112322ae455d8fe78c62381a701ce03090d3f961f184fc9eeb14241b58f749fc70c1c18081669fc3185c7344fdf89de1e9a7eec11517c13f6e13582871fb3195c34246ed8dda1ad2780c4c90a16187c6e58f009faf18c45974e7d8c2e39f27eac6170c2a2b827e9c1370305084e023856d04253f362668fcc8d8b05c43628e5a9fa3012467f4fcf9b8a191a7e6c4c709aa25727e5c5790aee12fa7e4cdcf09153f1e39883f49f773eec62147ab8f5614827e2c4c70c3214247024e8386d61222339c64d1d0619ca7e1c63116513f0669d85209f7f18c449d4fbd89aa1cdc6cb8647095e063a7ddcc29058a30427dcc33d1f6f097c1944fb584be09d27d9c4c70c2a142c702495f8c32185c4af4fb18c2a2ae25d8c1b90a26073a5c1cbb102322e0a7d7c4630a493eb62668cd09f57141c2668f629abf141c6af4e0b8292366a6aec63102e206cc7054d5b9bfe193430a8d5a8f571eac3b14cd999b238620b5cd3f1ab9059e0b5800b02cd3ea622c80cb19a13e9e0a58d9a9f4b18543214f958a1a3e5465c4fa38c2a199a7d0c14905f2366a38ac71500093e7e05e80228d471dd43514f9d99721d9466b8dfe8eb7193436647218eb61c822e4c5af0b9135060a5850d1a813e6e7398f99999a35ea7cbc14b0a1a35ec7cac7651a7e357a6a0cd411af53e4e155854e9c570bfc7154f9186ce13f278cc6171e313e3e2b686249f1b14042904f8b897a07a27c4c5910b26153a7c3c21904a13e1632c83269f070bfc2c586489e43039c790842684d309a41944f8181ce047a378c0e703ad176e38a86f08baf176c2eb854e9eff159c1c04101837e04040f04f7d8b12134431883d70712174c2118f5b0e853dee0d981d89ef30e6425f4f778f3a198a7bac4871d420fda3dac73d0f693dce2438f719b9e18fa7adc7370e5612c432383af02da0bc47ad4f6f8c523db630f815118113ca679481d69ed7179c1fa4f698abe328c7b3c53f0c4d1c3618b870d0f513d966af8f63999a148a7b0c5fd0c4d3d7e0be80a09ebb19643424f5b80d206b27acc39108613d5e041817d034d3d563b28ea99a7e358c7544f538a32363424e860906d238ca7a8c4e907e93d3e39b872b1c653d3628284570a421d943988d631e07170478183ee9e971e9c6c285249e930f5c3924f47896a12f40d34f45897a06a27a1c3891ae13d060f48f3f81fe0414011479f8c9a1e7a2cfc59f0e493cf66ba85209e7702540d24f398b76107a79bc09503593cd608a84289e67177c21c4ec58e561cdc7624f318ade33fa354c2e50d520bba797c4bd03593cb63a287689e5705ec0d64f29895a1092793c43f1ae13c961b483ce9e47177c2184f2189d6075a78fc5cf0d093c7602c82529e3712e421c43f181960fc278cc2f90c853c5e19781d88ec3039c3b04f158b9e19c2789c04507013c463028cb09e1f399c3314f0d8846))) (q (q (ReplayFast.packedGroup 6 0xae2878c803100a008a877c8cd11aa236c876cfed0ca206ec1eb8fdea1d70cc446650e982fa02140d350238692408a766c0fd08da3b32786c6310ca6174c78650e78c6a0ad2872c5c10b12114c1eb83890e8d438e26e846b0a591c9e287836b1c05108e1c483d70a120dac1d48727032a1c94211864b1e3d43860f381e5096e13d42964333866626ba86fc50f0c2a0dac6bb8e67090d437623790d921b712cc29650d981fa177c21b4cef893e424c30483690c9233bc1d450d788de14b425984b7086613e40f050d58a123a0a869c54303ea07dc2a485e1052124162c58589120943461998a149b8b18c46e250cf8a1e3fb27edc0bd1fb538ae26a8e2a9f0713547c14789899a1e22365c4c50d9542661809098843b07d410e5071859a41c275dc4c31d750f6e1b083daa19b15d4685506f80ae41ba4aac4d512a907ee0f581faa19705ec6d1509389ae424a109c2e30425432632983331ca9431e150831b04b609ea850c4c721813e560a88f948dcb0c5c38587090dca1ebc85050c5888a0e24211442d8ca206ec39240bf89fa02fc2164e138c62384a861c05b076a0e62840d08105dd427622c83f7213a3e32860ce6d09da1b3285fc1c103c142f60bd81ad1ada373285cc33d06b5208685c8820a177150429c85969b97187c6e5848aa173170440e50b78f5e42d66b186628f6b11043da479f8f3e1eba859c32f06b542c626b8515093542be1b3836508de03f421950ad86c60d942a0853909ba11dc1e483cb0132165a855c3630a9614e426d849d0936057c31350a99cce1992787c6151e1d065e0cb84bea14f01a40944b9f8b121f8238fcfc10e3e318c1198b9ea14b0d8c1b284e1079d428e80e8cdaa14306ec6a3c3371a8d427e25781d8863b0c7427e509d8e761da284dc36306ca025c27083caa133080412c509785fa4142787c50b1e1e122a84ac25f04ee0b6419150938a2a12724f7c0cb13dd424612f820d04e91de626487788ccb1994272866ca11f0bbc2b2908185ca17fc3124385808a159c1c243d380fe3e1a0f6c1ed07a5396e0dd8e5a848f091c840508d8af6165a845c57f043d08762a0821d0045422610f8292a10f016402a8292a10b06e46eb5083940e2c1419b8ae8a10315ec83fc059043d41f62d0825c9cc705c473141ff9a4a07fa2d3c0331a4a1bda2d2c5a50b4e3f7c335507b873611e2768c1f904323b442a58022a0f3086c12946ed866a0ccc50240cd8dda03322d1c5a304b941de08780dc9d27170c2a7405380a63a4a83ac1b30a0e072a7c6c4c31f1941ce02a810ca0e30b24637506f832e3f4a836c3bf0d853ece1a18fb2a0d7137c6ce506989be06a2833c5ff0569419629f8ca282df00e4090816ea0c716a42e3506180ae065c799505f8786158401f83829f03110c7c04f75898a3dd282ec1390176008a82dc4cb0a4d3d3e26885891e9d416626d808902ba069a3d5c4cb08ba1eaa82bc03f0ac20f0c1c04c5598b217c462a50458b121fd2815c39b0b2940162c5897a947b162451e4fc1846a08b411e8b909e9b002c06e4f3d8b1628e2799c03b01453c261778ed182760ae275ec00900320592723c00700260592714c83f1086370a444c87d08ba115c43c487d90fa111c4444e179c5226126d8c58b14750b4630c82d09b531aac186482980da0c32412cf3d03ad1c160dc878685a338640a887550e0a0b423b5cfc10c8d1c56047808300451916266858b1c92148a2a9cf991be111562c5864483a701040b441c98392139c0e944158aee18e21f8c66f1f7d01b61838301123201b420a439f8a0614821b7c34701e501b6180839f00da230a0c8c04502df02cc06e406d832241146bd87650e6234fc283876b0d560c0417889f508c60dbc55880cb0e2a120c2838d7b0eca1d9c412882906de2ac403681410ede1aec39b816f09ea2ae41f88aaf00e2115474280e502da07821f8cd7b0ece365c39b84cf09b2128430486490c8639a42c384af1556064c6d18069203901b60658d3f00da0fc21b7cd7b0ece365c39587370a0e133c28c836f02de0504828818b095e01c43218aaf0c12362a1b7c4cf06d20dcc55780711da23a120b7c4cf093a128c26c8609155e190c0388f0880db365c82881cb1f7a062c0b78173036e154c036807106dd32de05b80dc8e2b0da465b436f8e2a0dba6bcc04700961272695c53b001a15340b18627093d0e7e1cf876b0d560c04415882713ea0d1c815439f83224114267876b0d560c04178882b104e27d44c88abb1af618c43b187670e6e190c32386091ffa12dc0b68d9b028236342508ab1157236c419780f3073e0ddc557476b8322411426686ab060e0c041788359123234ac557845d0b1236a4293862d0c621d9c3b48abb0e6e35e47de87851c2e0da40a08ab90c12128c27985190d0a1dac5584d2b860207541838919200a064482284cd0d560bc41108d2b1562140c75e8e469a57136469581411b362642723c4d903aa4014266850308ae148c74287671b2e41440a08e47093e127430483691e9a2ae2723c02703aa401427889910d1206cc0a181d701ca391c0738ab307223cca723c04f01ca01a41cd8829104a230c03b812f08da1ab455980e90d2536a6266845d1c8e36a27e3cfc70ec9387e26a858900e2064c70f83b0a0ab0e240738ed4a0a313540c7419185e20c0418386ab0d0e) (ReplayFast.packedGroup 6 0x3c92252c4a5203f0bd42f59112894b12942ef8c40894b173421d861705ea407c287878f0e8219042e08589161235c425284ab2029407e26b850f07ca34fc0e6814121263464361856b0c4e17fc80f51f7836605c426a8e0ca16b42d455c82f506fa2cac2e684d70a2a10ec4d681b30a220a7446d847708de2c3c59084d10b1247c41c491f599de1b546ea51f386a61a2a8f8c58909a21cdc8a484ab1b55479e30b8c4286fb42d41be510f86a61a4285ac3530f0f1474348437d86fa2ad48f3837d0f0e0bd485a8b0a8f0f2c9c1bec4c723ce1e1c30a837d21822abc625c4531c650df631487870c2a479c1f2910f132a0dac625837d0ac247be2c48c56a21f0bd4885d10f13451e1e8f3910b0f0e2b542298fb11c651e1e26386190f0d442e4de899b05ea442a77ec0cb1dfa3fba8f3d1e7156a47bc8f3862905ea185c5929113053a17d446b847718a147be59391e7a3ce18548f5c6291885479e8f391eaa3db097c81e51eb9572131c4d6878783661e1a8f4c2f505fa24628f3c6191f61479617e8938a3c70cc41ab51e185ee475a8efc331155547362e084d10b12472c7f64a6b8b1229aa719c50906d616247194487898e14242434fd5a39a3f5457251dd8ace0df2719c4d11c65476e1c8846d21f1473615d8fd50c322dc27b9c4d10a120dac243863d0751392e1eb80e723991ad62638f72862f18c40dd83370ca6392c72a87af0f621c2439b863f05820c5a34cc6990d6947662c386090c7d391613b82750b763912719c4870ea2335c676878f1c65475e2c58640a3ab0cc46bb8e0f06ad16e62dc83e2998306ec1988d770f3a2d7421683d51982076a7bbc5c107ae143c7bb51d38b12314a8e8c3891aa5473e25781d6a39b110c21251cb87120f5c229879d0f4e065439e872f084a0fd471c90a781ca031485351c989ae34628e3c4dd072211ac1e551c584020c3a8e1c10d051d34561b28d14a347185c8d14f058e62358c7824e8385f22ab2365c5090b123a0c3658cd709561e3c6d551c189ae40bc8c051bf8d661aba8a4c7370e56192473783a8a16b16248894fe388de3f8a660c0e51981387e70f8d291de70da475bc6092161190e287817109aa039c77984ab2292190c2768eb70f193bce07383d70a1e3bcc21284ed216a1d02694c4d500e216240c98d290c8146f623785cc8b07143c33287a30e6e19242c183d71eee162459845838b122d320f6c55d0b2901460f680510b0546ee3048f82a21344241ab51b9865e40227f8c5f70e8e1e0c2558ff09c6f190471b85f6a36f14ec2a68626a36b010c8a24f678a663d9a8d9c2fd1a6d46c66338c810586300a386c70d1aed46be29c854b0c4d46b62c0821ea2c314cc8b051ab8a82152c31c9100a35314ec2a18594a34f14e42a08594a34b3f2c2ca51a38c2a2b8a8d0c5331fa1467e29d854303ea07cc2ca8252a33b09fc1294dcb898e372a8cdc3bf077a0964798c04b1e61466617c8ab89c9718c432983371c95465e29a853d0b2d465616e9193808e08428c8c06f1cc5463e1e2859aa31b11b47604f099e120b9a15bc13b056d3f3e3188fcf1ca9462e78e808704b13f3e2c58fcea313084c8c3c6c3216146162fd86270a6618e28c1ce9b1ed242c28c0c4d71a323a8c8494f89877e1e841c044e383e607dc13a43f784b23e248bd43f387e6138c1fb517f95e60cdc596517d840209d28bdc25904a215ec6515179926a0bfc5294a6b8b1629aa8bbc35b06821a228bac20104f928f62c58a3c9d370ef474d5173898e37628b8c55d22c2342a8b7cf0f164945b62b385ad0b8d45ae39b8648a2d315a410851678bbe3d728b2c5af0b8d458e2af8f670b2d458629e85c6a2bf14d42a28626a2bb453c824515b8bfa197c29a8f60a2b3237419b88cca2af015404e50b78c9a42da8aac63114b1454e0228cfea2a3453c8a04f778ca210b47bb50b7a16e3aba8a7c5370a8a171a8a6c45b189d449e30b9126a29710fc1cf40f781ee04ba8a4cf0d0c85451e2dd827aa28b15b410851438b7609f28a0c5650c4944fe304913d85420ba289dcd971c5544e61cb84389c1318c4704513784be0a4289ac109004544ce7328a7e9e3b3c7412c5131999635da897c6150c2e2ad2896d09904023c7678e809ea2570cdc767512986020d6a893c4cd0a461d9c39b8d971ddd4496866871ea24715b431351218aca3f668318fd90b8d447e0388ed29d3b127c26c8e9ca23b07cc172511b8b0e0f4288cc093040e094288bce311b32359288ac7a1034d444e30b9105222337a4320510f8c2a43da704c1711c1144362c48f5aa217186487b50d186622bda376c6ed21a228726f1c3571b261c642768d631bc5442670786649de70f5c07381d71de61092883c5d90d093d4633484e589ca3d42882c617220717043324e6389aa398a786cde90cc52d6e1eb83891e192b4656886170c2a2b3a568cad10c322d6a880c365097d43fe06880d700453a2e26d81571d15371e2638dc6a1fb0aa487dc179027d3d1625a8f4480cf05f40334e2189663882852c09721764292868c33121a143e61e883cb200b158467f47f98ff21fec0114d558fe61fc4011469d8b124012298cd55075101ee0af90f480f31a74298400180f2000403d46418c82129c32450f78a12131c2c4836b1b8f371c3244f0f898e3c3a87ac3051e7543ce17782e50bfe)) (q (ReplayFast.packedGroup 6 0x11dc2378b0b163a13442c483d707121d1c2e7834b1eba18b4886874316c11bde1f3837d05760614188815f0b9a145426f9093093e15ac7c481a51d16345c35046ef869640220fecc2917122fcc6088c3d0266009c2aa823702a61bbc0fe46f38b361a7461e46a198522e245f986f70266009c324c6a10e050f9e1f383530d161cf473b8d3712aa239432489a90c2a22b40b882fd1a52268a324c1711cee11d44d4850b0c2a268c17e85891b8e19243cb8d270de60e8c7f6473d836634dc39e8dd71c1e06cc6eb85171cee11d458590dd163a387e2238c3a8e7b1cf469b8e7708ea387c49a892f126618542c484471fdb314476c8c4c9c3f145c86e4d379a6e3fb40b882fd0b9a11d421d8e77115a387c4d14fed9a6e17342338475087639dc28981b305fa0a748fd4d378b9a11d439e46618c7e1e343c781951ac6109427486668c8707146848df906f61e8433043e787ce47ca243c0b907c50f9e24383e71349121e24382fd1a6e0f9c4cf848707ce3fb482890f70b820bf44d488ad0c2a0d2c22d8643130a269c12f903d21c543de1f384871fda414423b8ceb09e21d4c61d8441134d414617e910b1351407e2c58c3c9fdb0df47f685cca02b40bc06e4ef387de3bcc3314fed8876135c0b882fd0b82407c363905105320a740a08977115a261468c9093040211dc12f86231e2609d27a8c3770f4240bc330cd790099121e47283e783660f9c24386611bae2c52330c931090f198417e81b3090e227c7a1c5c10a26032c22d81cf1ceb1b5c36d873b0f523d4249ec51303660cc47f6879d0f4e2d7436c81db039e0394062812c890f170433082fd07ce144c0d989350c2a19943d386d90e7e073c243836b07d624bc23b8c3a8cc30f9c33081b31bae24f4707c29d11ad24f60d981711b260cbc6eb8d37127a2bc45b0cb6108ee33ac61d84f10882361e3a98b1c96c32d842378c3b08a62c2a5b0cd8708a611045b04d8796162c741c483d7128210942e780e519862a624a0c43d1e8524f60b885130e821d0c3a48d3f1b2e1b9c37980691b0d1afe0a986bf054d198639e83e70a2617043308e0f1282185487b84c70cca405449e879d0f4e1e8c2578b5d0db21cdc6c386490132162c4814e0fa3c6383c7f646618b820f9c28981b3126a131c30a91090cca4054197879d0f4e18b425581950db21cfc7ae85df039e121c2e7893307d635c21f3c3e70cc20bf4498466187ce17340d985130cc21c5e14e88d28cc310ec237847723e90f9e1f382fd0cc10f9e2e6843b09ae144c1be83e7065e198426a87170282346430486231cea3f6425246618cc21cf614e889e8cc31734289846f08ee198417e873d186e0d2c4958933239a24ba39ec3550cc3173421d84d70a260df41f3832f06621cf426a87170282346430486611ceb18b42e090148cc3050461584d71a320b5c33047179c6235f473a466189ae0aec68c862305be3f642d3cc1118522fcc2d38c3e87cf144c0d98d9306ae1c5c38c871b1a7e358c80f8737039e3bb433083e68e7b06cc28985cd087611bc23b89330e7a24ba906c4cd23f1482e28591729b0f06cc0e78d8703ad0df61a9837d0d15482606c841aa4030dcc1e651eb8c8237a433250db8a1635da534c58b0b1229a21bed1eb06fa2ae2369c0d902610df68f586d306fa436c5558651156e44bc6a150dba3be2aac0dd91b312322adc26d84cd0a0a47e436e87630eca478c5ae8d3f05e2481c4c8437d8da647ac1be8ab1155646cc90089188c57145c23390db0c55481e0d981d9039a394e0b68e529c5b342471646d38da648161a58c36a407119c2964c3588ee1732394c4df0a591b4e887865923d60df461a8609156244bc73b85170b9a135c8588d8d155e10ec233836907f205042688589156613f41c481b10752264439485130da534ae00f8d2aa0a70de48584c35a3d60df4829839b156216241aa8353186a0c2c900d06b053a230a61acc351ed230c2829d1eb06fa414c55844178c5213dc2798f6106f2159420b51fd8c96350a8fcc5050a4547ae88791eb23fa47e483591ff853a236a8fed1eb05ea0d4c8fc91fd0c520c2c61a8619164d47f673b82f50b9a10ec23a8b0f11b624e40b88e1ea3f347ac1be8b18a3d70df48f591f91bc641ac4d251f98c2e47e431482f5186a0d4c18551f9a3d647e46f1c29d1159139e30b82f506ae1c6c39b8eed1bc6139c6c94eed89523bb28fcc5cd08ea47ac1be89a4a3d7185c1be91eb03660bd428991f9053a173428982f523fe47f423888d2a3ff119c46951fd8b9a10ec8fdc8d10e7a23528fcc5cd0876145423a8ceb08de47d6583873d1625452617e8e3087cf143c39283e70cd142d61988af49a431274690849e894b170461f437d86fa12944c8501f8e62358c68d8ef30cc90df625290b506fa443c0d9850f0b9a135c21d901f0c123464858814106d2073436b86db0e761ea42e08d1b8a1e346a80fc5cd0366143c80f88c30b82032c33291139bce073a80fc50f08de11dc5598aaf1e4b170426885892396199239ec3890b121cf2252c4a523e51cf6268851509ae45248fa44a586a61a4485a82f506fa17342529113053a16244568477134512961be85cd0876135c85a81b3094a11dc235901f05ea47dc28785c1220a444c14e82990f3a1e9c2c3889f11aa22e40ca873d07ae026c6b883ef070e) (ReplayFast.packedGroup 6 0x10ec28983d70712472c6a983692162182469443ad8b9a11bc23b8513166243b45a641d989aa2d2c5998b4f0b120e243218e990f4e1b643978e7303120eba0c7cd371b8200cc2c18aff1a6e47dc0d98dc102e200cc2e684d70a2a1a2c21d847708de2a440c78acb15922b342e0858923e20f5c1c486e10e8e3b540ec85cf01ca0cbc661418f8b9a11dc21d851509ae06cc26a8171075a2be42c491f10dc21e0c0eb81d90bee039419785cf1eba18b43238e630f2e01a46938129031e05048e043ad8b7617045a583ad1b26299a2c1c513036613540b8858316a22cdc2e086510cd21e743d38b5d0db2349c0eb8bb1214e064a2c1c4d50b9a135c28a843b08ee11bc4368dc70282127c3048e990f4647c45a585c10b0521b62e6846f08ee10ec28a84d723ee144c0d984d502e22ccc436886f16622af459a85c10b120eb48f883d707123b547f88a9119de296c370873901ca173c0ec83f5065e0314816829504c237e2321c4d70c1218f468c90b102820da473986430751371e7398d7d1c6137063c380331601364e100903a9b1b40d41708d8a9b0f379c3344ce388d2338a6a5d0ff04e934e6019892c9a6f00cc4d04d299d322ba2692cf991761347e6d8864099831ec4651c7370c7d0bde6f2858f05ee44425eecdc3097d2d867578d4b24152c36814812892ab1624320493d8c2a39a2470c0611a3d213e2c48b0c9093141488b46cb88a61b2a39ec4c71f491c9e30a8c4a8e37143c781471789a21c9a03cc079054d1bde0b8893880670d4c01986498cde1a2a151c1c321f900ce01982a3165d0df62c58a5685471924019837d05460bc417d886110ca295c379829d11b62a7487a8095040205541e98661804643fc077812885471924151833103760df43308305185a1a0461983571b261c6c25484af0e6e3702330c0330532295a324c2a3066200cc8f28d390cc10a8e01982a3165e192457a46f3811e056c0d2464986aa4812151d10f0066192459782a300660df414c8a57060a30aa151c6f300660df437b8939053a236c54e86ef0546097c1008c2b05aa33ac13a8bf301ae03640a59181164d1bde1a9830f18551bce0198af48dcb3f2c65146a188ea1732330c3311cb624e2324c0331359169e0dd86e48aaf142c30a8d7687cf04cc32442a3869647b20ffc58f15d500ce019910e83fb05047de4033854600cc1f384df03fa267c30a850b1aee47543ce87a705e22d7439f8d611ca645ca0fec2a300660f9c1be8de303fa17344d441fd88ee41ac0fe81ff07db143c58a42a38066144c1f384df06fa0a8c83583ed0c2a155c14e88cc87db137c8358e0f02be363430484df0a2e14b4233843b20d639dc28983ed0aaf0cc46bb91d50f3a1e9c1788b5d0db2481a1f6c8cd15e22bac577909309a216241c480e706d219847a784af1da90a8e28981b307ce0df415184c70c2a35140a083ed0aae1c5c7a190ef119a330486f88d08aaf43d42ab85c1127a199452487a305f6162c8b545578a26155a1f6c37d07ce0a8c0d9851308760fb438b8f430b4e11ac87745a78c2a3d0c71988d087db10ec2638615036635140a0851321ea11dc23783ed0aaf2bb452782fb23a90fb630a8e3315d63ddc58442a383660f9c1be82a30aae0fb42e64557962a3d0c46b43ed8a26137c0c282bb0a2a057c849849f0ad618243108f891d16069415c82f123aa1a82151c51303fe1734578893d162907fe23b846f03fa2bc458a8b0b239a2c720fec4df030a0aec28a815f00f6460424f859b00161e846bc8621057207f2019c3e7006607fc8358de283ff169c01984830c2a1bcc25289a48067169c30a84c709060c441f384df06fa0d4c0d98d45029e05140a080331cee145c835852d0876119c345865918860a8c0ff83ec85470c440ff81a9034a30ac0bc817d05f60a8c100808f210214e429d8e2d00450a8e2cd9039149907fe15d830505ae0b7c2cd8c29182230f4151855503fd0fb60d481a502da01a426388bb15262a5c762905480670df41f385a7036600ca1f4c3691b8d00ce1a9868b0906185437984df098e35140a08145029e0c441f6852d07d2310c61f8c3b006606a40d28c2b09760bec2ab884911c1155e2788f2287d3120c30a86f321ea155c0d280970112166c1bf8c3f187630f461c83e914d1155e30a84830aad0fb624186150de6131c6a28141028a053c2ab81a507da1bdc61f8c2b05f61cf4424c09b0b82293a39ec5c1160e293c2c482010d5230f237bc8bb1e862a521f6c48308ee43d4044812706fe0fb2379d15118850fb62cd8c3f187a2eec61c83ed14d100ce15d915105ae0b7c6148c11006630fa2abc31118860aec8a882d705be30a46088c3f0546155c0ff45a78b4e26a42d383e70e7a41ac707464399da1b5a2d3c37d07ce137c1a985cd0a2a057c37b84710d1642ac849865906f60fe427e85a7038607140af8643035205f46aa4643860a1bca2d3c1c3038a17340af9093080a101c26f8515093e11c423384750622075428989550b4e06a40be8643021a21248d4884f0b12039c5ee45a78576345c16f85a680670a8c692803292ab06c42e6815f2126101c238846708ea10ec28a84df23f61f04178864302fa06a239ec6f706a61a2c0d983e709be2c547a188d70e7a14b461d84f108a611046c38b0a8e7b0f9c58a81b31e86235c2e084df0876)))) (q (q (ReplayFast.packedGroup 6 0x202e2e08fc70a491e2e3188aba885f05ec343834703c610bc25a862d13221e2c572883b1072141c8f182f100da1914522478b8d0e2adc4c88513085e18b43c5882d05e201b4322880a905b13342898f450282148c3f7cccd1ce51e2e21784b502f60d1c0f184f520361e2c8f18f45001e42ac0b4478b8ca210bc316817b068e078c27a82f10f1618543f790ab10651fbe4c8842f05e201b41a3851302f6078c0d88d2d2036133431685230eca1d9c69f8737039a191c0a08a3d1e8e3df404880228f7b13342c4851f1a7618fa217cab90d0e2adc2178fed1cd110be0bd834703c613ec34284f51a5a406c34384db222a12fc217857d1a2a14ec2a688350fde20e441886271ffa13342258d8b0f7a333c41651e3835a06a402a803b20b9475601e856304213fde0bd8ff6a22b136c0ae9114a3a305ec7fe51cd9b7e10a2667c50f0196333c5d8519385c6464a8e5c04f004a044403b5169a2d20a1413a5169808e45a4142827aa35337e48e444a9895212b41d7517389a612b40c3c187075d36b626d8dac9ea313647a8516d990a31bc15e8c8aa2d706546b48f6a9667144c69f8d631ce62ccc6bb51358da21e747398e991667050459951319972332c74c512f85be451288ec0a9019d305e634822d18bd2fc660b8bf1090a304a7bcc5811ef13cbe0bd8cda997f06545ae8f2e88cb119465f511b8a06116429251178a063d2286bc13902c520a6414830a9ed710a421384ab1dd11b7e07d90d709e213d421984bb03c107661eb844301ce144406581b303ae076436f87311ed544360bd81e6a217002c00382b50a7e087a0d0c05d00c212fc0d0830a8d8b052c3624fa182e23e827c7cf8f05d144260a090fd83123b4a87bc0df177d43be0dd833103b536a628285248ddb36a41854335866a1bb2874c3ff22d9435626290d49efb13848744f5b89a23d6a7a9c4d11ea53cd62208f7c9cf3113c79a45a589a239e22d0c5a10b493bbe26a8eee9da304ec7684f158a0a44c48fc4387870e12ac78a84389a8f06ec6b48b5d0ca6351a0ecc0e703b2109a790c0e7089a43bc292832f0ec61a145ae81950b9e3c820eec44d03b943be226852503ba1d8a84fc34b1eb919de5ae8d690cea19dc276909ea1db173c82850df84f645a413a4d759aea149286ec36706c6107a86cc64d0cd12ede08c8bb6a1a3177c8284849899e2122743c069025507760ca8b5d01ce07740ed84ad1d0d3a0e741892c9a7b2ac469e8b14957b11b455e4f99860a3e6274ac36b1d2942a62828de4a14f0bec8eb4f8f9f1e0b92293c4630a4d42062c485f6a0b7107c20d83dd08fd3a26073844d1d1141560fc911c810b021466e505181fa11a4816c3dd08693fc6665866889cf0cc42734feda25e2c9c30c8ab880cf08640334f998136337273ec2f91cf93ca622680e7032a2d7427684e91e5134a61bd849c83fb13342c48d2908ba1d9c0fe8e788207040c89a4f219f323c827e4c5df16393c862268f209f7b0bfc3224fa580d242626f0c0711bc13e6625684289eef185431f4f738bbe3dc61ee84651eb13d8e1eb8f2f81ce3ca26e7c6191c32373c320486f8a0e21bc2904f278a0e3d8c83a4f259ee2122a379c3050de5369e0be8da69e47098413d4cd999b232e2781c4cd0a0218647e491e09dcf148469d91e09dab12d47974ec59a123b9c0114e6382f205540d34e5b8296122a71bc1711c6d394e0a58d5e9c83370c3424e3785f23902719c00d003e058a716c0b901c10ec622e83b09bc7026436944b199ce0e2425887429bb3127c25184d90d851d661bd84a2871b0e343ac4dd78ace33fa6e0c4db1eae12741bd80229a7303647894d3781b204a2694c45d0a4d3466259843299df15bc1c14c2f893a3a8c24f445188a23dca5a8c38920b61d8c0ca8f26854705541514b4d84be0a3a5a5c4e102ba3d4259bcdd5093d2cd6094813101ca10ec21247738ee626ba19ac33521a12cce30491c8966314440e64acd8bda30ba564c20b04e92af61c890d894cf3c7c7934a5b83f207dc19146d388e61b4a4a4cced0ed1063e019818f1605160e03481410349063e0c7858320d61a4238dc71b0d0921be3b283e99a7e357a0c7c03315f61a442c1818f0c2a0fa4625894887d3185426f850f08ee025c2e0886f1c42446c1f4486f898e185443743e99c4206941e582f107d125260198af890df05048548dd8831f063c0198afe90db47843c787399ac644121d5c389087a0eaa0c7c033031e2bea38dc5cf1c6d063e019818f0d2221bc2e6843b08ee11bc436871b15f217042c4873902ba460c4a4473989ae34647b489488e37173423b843b02be424c1b48af91e9e1ce43d1871a9293315c8ae8c5290df173421d847708de21b428789491e4a2532436c50f09ae182430b8d1921620da4437815f159221b4566486f8a1e25244a6886d8b8213442c483d723a11e0e14a874980be087a3a3ce8b00451cbe2b385650935190e0a08d5e8b07063c69c43ad808205920c7c033031e2c0a0ecc7490dce075a0c7c0331b8234dc0c781b31bae367426b8afe831f34dc0d98dd70066063c57f8d370a26370401985cd0d1610ec23b846f03b20eb45488af915f6162426a8e8315fa145426b83d70712354c1b490b1093a0b6c37743ad8b822bea0eccdc10b9a11bc23b843b1a6e135401981d9075a162457e85c10b9a) (q (ReplayFast.packedGroup 6 0x2c5c67584ff162a2c646e58aec8f17025c2708f7d034e05e487f43e186060c1c3c58b251faa14241f0478b812e138423b862921f212ec1ca878b164e185c3f5478b8c321faa336c4e1012e0c0c18382f10cda11dc87c86871c420504402878b148a291c6f68a40900b29d45388ded14ed1e2e52991551f8919b653e8a7312fe290c530850902a238640dc8cd484f3025c0988477025203bc18390a5060608942a180f70da61384314866d1efa38840d3817914aa09e43bd8d3b041e1e2c80e880122e215d47ea8805045631ea402cbaf0bce2eb213cc8050e3e087c140916104f120161de9171009a3e7c13c466d81ee025c098847701de0c0c1128129060e45a434481410da6138452a80f5100a202c023880721be12e4336480b8e3e45c413e4807808e34ea402c21f23421e2a3f5cba9047a08ac6538c7b1f96087a366c139038d03be112854301ee025c3698cdb034a3b540bc817d028203bc85290ff025204c423b9029008e012480e86cd050a45c413c46cda2e21a2413c866d850e1a143258b2b162e33248b743e1898e122c3a787a3165635dc57940ef812e1b4c07b8cdb02fa05e476a82250a8619b4094813101de11dc8cd901d0b260f84101885d004519b604b8cdb02fa05e4112854321fe1056856885c844b03dc28e82250d560d6c1f1c3450d110f8612882890502201413c43b78ba645aa112c0970da603dc2a190a5044a05f40bc90ff07c204c4236817b02da0eda1f0c5010a06141c4e143b7899a04c421d852107c2284c098843b099a14843b387370ec606541f1858b141a283c1db8a0a87c7133429087651ac6278440a86150cd90f86266812901ca20d43b38737135a1d8c0ca8977134e26944d4858b076f0f5c30a83e11669089604b84e1034e089406b804704fa025c3699171012e13840d3822500923744003878b008e1c7c36980f70282035c09480e5026210ec23683b70b76002c004830305e2147413a85af07c63ff47da81c70a3613f432584150d991e2e032821f0af60f3a1dbc97722e21c7a112c225012e138407b81a702823744181899112ee3c0c4d44225812e03dc6e884e1034e0c0c3f583b702d23ff436991db0a66004c10f814105e2089438f877b079a10ec40380c5025203943c5858b1456284a3c5c507106a12bc3224225812e1b4c07b8dd10fd60edc27091db0a6a0c0c0d3816900320f8c7fe813902820bc428e82250ef60f3428d843b09fa202c32580c50252039420a88150d99105628381b30a4a1d8c3b28b5d03ae12bc35e8d3d07ae2942112c0970da603dc6e887eb09c2476c29a8303034e05a400c83e30a8642947fe84150a66004c10f81390a6e32c40a0851d0a3618a427e864b0cb21e2c112843b107220564f285c113bd1e2e18186291f7629147878a408d9b279478789e0882b1fac2998dd10606025c27081a701ee05a4009821f0a0e0edc369814105e213347b284150e3e1dec1e6843b0b161b3220ad15513c2277c7e289d6876f3744181809709c2069c3f585370a6a14cc36980f723b6050485285430ac615742af81690026006409c821f07c610541db903b04491b363b5878b0ed61e247e14225826203141f1851d0a3613f4325865f06de20548b184cd1e4e38147e386170d9a31bc5d48c7b044a278240ac36f100e26443c489a8882b13840d381390a3a12fc20a851b198d1fae04b84e1034e03dc3698fd10fd60e4c7e583ce8e0b187c38248059fb21a223f5cdd10606025c27081a701ee05a409c87eb0026087c10880c5012e1b4c27081a701ee3f440a085970e3e0f3409181e11009202e4bb88078a0e3d14405480592ee133479389d88fd7084404b86d304fa459486f454381ee025c36984e10a76150c006801f100a33fc3f58303100205a40d34801812e165c80e47eb812e165c85140f7812e03dc4028c350fd62002402c1f303ea0c1c128480183e607d42a1853b102a165c38f47eba3a203dc0f981f50a8614ec04b87eb060e165c38f880c8fd707cc0fa85430a76138466d81a504a212ec0a0859707a21c7c21d880110721faa07bcc35012e03dc84d90a5060e336c797816d215613fc42e843b100e031409480e5100a20943f94807a2ee06940a0843b0fe62b946af81d10372201a07bc0971d1621bc87f817d1ba20c1c7be815f0282031461a86d313fe479477380f713551b5e288851316d503de04b86d310de031474590ff1efa05040af817d1ba227fc18391e51dce30d404b86d3162e06cc04b80f71efa05040628c350a22072c36b873b163e0f5c66483f49dcf133477381b319a13b9e26689a50a0626b44bb89910c2e3b9a3b5c4cd0ed5479604b8e8b10de035c21d9029025d458e4d3843f134927fe04b8e8b10de43fc7be815f01ae05f406286d313fd3f1e517843f145928ae26685050a421d9c39b86410c2e27d207bc46d01ed27fe6e88307012e3ff48c69029025e10ec23b8fc7145627fc51a886d13c53f1e40585030a0e14144e3480b9416284c40583d714193d16283907515cb34fc3b28524905b143c416486f812e3a2c094886f06060c1c57290289b73458468583ce9a771dec1088563079d21b630b886c95cb025c270837720b205742509163203920960d984cd0a0e2092437c09702523a2c0d2815d205120e6266886e906b133475c4831812e36e2416c3d7087e) (ReplayFast.packedGroup 6 0x133472d4e238a2a42aa6f3c24d23a937762628e6c999b132c72b4c618d2e1c4a62dc4d505f23832624c1711e0d2fde2838645095e366a5eacd7b02923d52351c249225d0e2e1c4838b0d452f0626285891eed2efe73c8e3896f3044c5bc43ab87120dac1eb83ab1c8610925dec303154d2aa675786151dc92a9e0af8ddc954b2e541158c6095430d0c135c0f91a1e3ecc7fe8aa1037e12dc25e886f0a7a15fc1358294954303e46878fb3051e0a5c0df8e5e8f2f07dc0fa80f906860a3a3cac389088e174c8278ee0895301c42c484611b561e543cb8ced1a4e12a24c6c2870861169e32985a6931305246af49878b763bfa48bcf03223522fe065911b199a07222a1c4430a8502fe54980bf11362a4c73b8a95122e22fc2e584a4922f39dc54a80df1cee172c48b84a51319245e0658bba922711042e0864d21b2174c5d7879c918319341eb87b51df122f67ef90ce913739dc23b8e228f6b1af43d740bf9526243405f87b519d622ec14e8a908f6b02fc54e87b5152239dc2e585151136037c54a85c1177e22a446b489b9cee2a542948e770b9613c42e08c4f0882226a454c2fd0f6d226e3a98a968f6b39dc2e584f1131a261c2e08529229a22a462784410ea6262205fc0bf15250fae1eb864d11363b8a05fc98507d62a9c3da8bf70d0e2aa42888e7701be22fc065845b177a11ac2948aa50ba62f041a188bd0c96194c55081c1017e406245ec5d307ae3b8444dc7af0f661af43a281b11bce40323dac985154e144473b85cb07d61a1c2e088bd122e193431888c101be226c065845b0f6a2f5423589129183170423b83e11226110462748bd9cee172c3438bf70b8239dc06f8bbf11823d7c46b85152096438c45e4bf79e8a33aa553ce7715290fae4c2890d1ea20fac34389f287d739dc0d98f631e5e1a1c2e58aa30b82230423b8c35189e2a9c0a58ec30c2a2fdc1f58c4918b53cbe7b18e770d0e172c7978aa29ec71a1c5544f519ea22a7445d8c3515323d7e0a58dec9ea339dc54e8a950b963cbe2e08f2e9e8b13d47d941d982e2076269dc1b31a7637ba783c4d300e23c1a4f6c58913d933f667e8f788a6313141b5843d071214c2797c10f21ed3c3e0d987789e0733347f7469f8d3e097207bc5ff01ed35f66be818c9def00ec77b4ee9816632ba773ce591b7735f46dd4ed5802e00840c1910098f308d463c46c5836613243624ed389b605ec7fb911523563cfa765c01d0042071c7c84e0d836605c47064e9b880e3a6a764c1a32359344e26d849a806b00d46894e879156185c45848078736027a254c4a9100d352637980228f6f052c6a446e7818a3a1a371c6e70f6e1b8c3a280e70ba63daa71ace3521a93a9675884be9d1702540944e7b871211242144673898e185431886729ce33ba4862448982961222733cfab1cb105ce02781730319396e30a8d4e9c6b1d2c0ca89409b5f03e4079902f0f4204a253bcdaf069a196425e8a7703c9388673886689c0b144c0a491269bcf03940f24dd1838213f26e5c50d1cb536f617e8eed212d1ae63a784ed1d49150e06585430d723e026d3c1611ea1365600880dc8c7b14340a581ca83173b4c0a0818b031a18f48b94d6b9bce1cb269ec4df0606057c52181a48f1705ec6b6878b1b9913be328861509de1e9c86d4d3b8a861b4268ac16d1dda0bc40d44d0f81f2408a5bfc4b9079529d620381908ebf05ec53a452f8ada464a210c1c10cb20d34194421599f6108410a852f0ebd00ae0158b7e99ab15742e34ccb869e042c34284f709f610e425d81e8822304440c6447d88fa362c23f45e3816a0372196c1f903ee0cb21f7c3ef0bc60ea2664c03311691a063408292998f05f43cd4487890e13f2654c67d052d32760fa81f7052532160bc8da68bdf162c17f91908bcb17bc2f28c9b0bc632722f7cc9f194a17bc6544c818c2a3a64733920a98f706fc0f04c0398f6300a633cc6705820b2c6324c6798ce0b146404c7b9cf6322a617c50d1c69308e2e991cd1df12ebe0ca8d691ae212ac3384bad8c621ef25b5c517240519ae1fa8e710cd50e7e665839e969705247cd41af8ca206ba59ac4cd1d912b96233902c94ef02fc3424a7589be29ce88691e303c51c36328870c94e313346b590c894c33e2c342469f8d3e1bea528c7a1185d290e28a87a12301290606a80db004528ae21f839f222e1d8a1aacc3706aa30aa166cbf318860b3461549ff896e21ba4efcc370626308a4ebc56122a5270e885821090df019410f8063097d209619e9008902b30441118c18858f20545fd8c6f058e319240ac81517fe0b146044815859e0b0c642480b8bf6180c17645f98bf20a9a403c4d31b7920061a18fea8fd705ec0d690bd0f17049436fc1bd03c119b62e085130c9a339c6ca87408a8706545ae81b31ec50f8623786de81a7025c270851906e640d42398b4b0796055c68a80d31d950b6e0d48f5f034909e60d28f890b9903de16d8cb081df03dc13c80ef06b2402207bc27901de0c1c85283030a8603dc04b84e107c219b40d38179056a14dc29f88010ef63ed2336c0f70a8603bc1818307214a0f8413c813b02d2011c7da43e181ae343c3c5427981de0c1c85282250a8603dc13c878b02820f841818ab70d0e2ae455a8ded15750f862a180ef060e429413c878b0282025c36980f7044a031406b866d07c2))) (q (q (ReplayFast.packedGroup 6 0x151c214c33d08511b8e0738c230dc612b437847958a2623022a3c363216221644328615188510a6312862710f2424a20ac6150c810fae11288430f2a214473685470f9e12dc0e087b3082a1a1c19f901901ca20ec3dd83eb1cee1f8c3e887e908521f823f1c7ff0fea10a62e984288fa321ac2e984291ebe21ea3ddc00f004205943f387fd111e052c44b43eb910a1fa43dd87d10fc6174c227851307d522160078021003a005c4358d551ebe2162438c6151b8920ee1b190b1107620ca20ac415108d1ece6878e6c882b10542a387b2902f424c17090b0882b105473647b38fba219443582fd09aa0d8c0078021003a005c6aa88a9102e3adc42c474585fa1f72214c3891dc61ecc3a2844708511f3e6c88e6c8a8f39b40bd85471dca1e563e7885c8a8f39b47358e6d02f61f3c11285470a7221c426f91011c523bfa3a1c7430f621e523e7ce6d0f9e1f9238ec6310e3a19c23e7c1c10a3a1f3c40d42e389360b8c24e47cf8f9e1a22440c36306ca0f2409283ce90ff216430a886490770d8c010883b093a21e6170835a9077376c68b835a90670d8c007802102c646bc250482f8296353a40fc17b1ff5105620a881a903b0c1c79b48178c62384439644a78a1e244a21fc43f0a06129c25585211e5a35c2409c4cb1282065463348119f722a723fdc4f51f711fde2e98e708fcb089442147d5865e3dea3e7c34b0cb20d9c8f684fc8f9735443b2451b8382406220ac6591cae0d348f64225844a397a1f7c5071c29089611287e50a0e2144266844b0a421d946b18d3f0a8214e420a851b0ca242a474c86150cd2207c41985bb176203148ba8597203e0fba28dc50703721f9c70a888e882b21443f28415044a141c266844b0a421d946b1851b0f96433c40887e28f9714e42a3851b0b8e141c266844b0a421d9c39b87651a7e06e41b187e71be220ec0e681cf0282031454e87cb22ea136440b91bb0941176e17f8bf68a37141c266844b0a421d9469f81b90a361f9c2ed81cc8f97133422585210ece1cac8d3887f0b121b246668fa5102d176e28c8507099a112c29087670e56207443f8589199a06240fe451b8a32141c26685210eca358c0dc86510fee3ce433487d50f7616ec06c90dc844b1f9472c822487df205c49e8812844b214420a87e507de08943f2850710a2133422585210eca358c69f851a87df1f942838851099a112c29087651a7e176a112c4cd044a28ac3e74225910a223c1f7887f044a37aa28dc1b90a3642ac3e58fef110a1f3e49e88808f971f3c86787ca8a37147428d85db89b6141c0dc81cd0282176a3fcc6531dd51fde6bd882f0ec91f9642e841510a2003c010801d002e21e43fd87e509aa261c3fc86870ffa0d8c85886090a2a135c3ff86311df21ec439b852d209618fc3fb84712089261e432887906c6216484990b1110f05043048b9e8ff7388c3fd888f0372144c34388910ba63be446087b10f662204395874520d639dc46b8bbf10f51f961b187e50fa2424c85881b9028218243f38e990a2635ba43cc41510a221e44c386510c2a221c3e88e990f3a35a477586870fd1221e241854b0a72261c3128615082a21442a38541210a1a1c4434987801e120c010887902ca10543fe87e702961a1c44bc8510a8e15042f088970ba62fe243cc8790a1a142c3fe487990ca120c2a58539082a189442888790d0e185442885470a82221e2f087ff0ba6317243cc6150ca2152c26f83110a8e06e474c88bd0f3a35a477586870cbe221c8d5851702f63b2a417c51306c60d9c69f8d63039e261c334481d8282052c81a888e9023141c3b28d3f1be2358c1b18885105e1944734893d176239cc3048669110203140a084a10b76136443c86c9102245d440e4a2b837219445154f398a0e133429087651ac634fc1b183670ca2333c5d887e30cd2031428c8f389cb32194783893d10b13936181835a9bd72a7449e881e909b0d1c74747c981ce0e943e445db86c612843048e6910c910562ed8847001e008400e80171e8a10546aa84cd001e008400e8017037236d428387630eca2d7469f81cd028221346f58e590fba20ac8528e4d1f3243c40b68d60909b141c0dc8db50eca34fc0e681411ac6216481a884d219e219220ac5db082a3d12280c17b0a01220e1eb88829e8b211c797c29d0f892e7e2898e730db61ea46bb4b518b12212a280c34f1ff50fbe2258f8d0ece1cac3b287310a02132c1c483d706d60fbc5a845db8d22469c423885106c6003c0108f2f1e8a120c84990b102c60b8c17082bb0bb641143e882fd1911176e2ed82fd1855176e0dc8363173e1f9c6368c89192e144c01b855b05f622f42ed83709e8b469c2a585390c4a3d147a88b9f0fca1f9c7aac61518ad3d4661e858910fe22a443d4f45a08a1f443fe87fb05fa185488890da9e5f388c79748bd8ca20f5c45e4f2f909613442c4886510b2137c0078021003a005c32886150a1639743168033220205ec8784f078a3242aa781c6150e7a37a474c4eff82f63b9626f91aa9cf303145d84213a126084c8584e5d8cce358c72e4bbf889e13442c48389177d319e3b1914a8d63319c8b640cf86863a3a055c6510a262ec47398669005a02ac06786b120f939b60078021003a005c87846758ca6174c33a4e5f801e008400e80171aa9396e0d98d7f1c61395e0e08f909c87) (ReplayFast.packedGroup 6 0x210e1798b028aa7141c2a9467b88c6236a2fccf7315bd0bce179883709f619ec74742f38cb20bcc4218d1123be27da1f3c133005a0f9c2fc484b9b9a069a179c2f3108520ee26b8d208663136c69042f3865e20ec32a84fb0c9613cc19882f3106e3a3c4b586171a8642845cf8a11141e050426f8d20906f0d4c18591e918550bce32c832f06622814425865912560bcc1a98836909713ec74743318cb20cc44cf81b310761954279884b125621445758ddd15e2136c69081b30a26192c0a08d588b63144c32584f31a7e358c0e685b10ccd214632c83310c9621446fb8af290a319642798ceb053a43aa425c6590662316c4cf483b9076210c50986592169210e33d8c36907713ec1a982f50cf6078c0bd8837861630aa417c09504b120ae1a48f40904339dc344481f877e3b1a12bc27f04ad014e11680528d3308b434c80528fff094c32b8a388ffb182417745998736166203bc39b0149013e027811500ed1fd6361852f09351fa617d89d88fcf1cdc6cb8e4e8fcb300c8388bfb059630223f1c39b1efd0c7618f831c8fc304ec0b247bb83823e123ccc4bd13fd116622c8cce8b93114c3dd436d8a161e6201bc03706d914c6261882e8a13142429840678106019a244c4c90911156e26b8a4286e3156c1b8426f84de1722015c06900551f460918a748ab313246e540358ab200d23e7c5fb1d211b5e28386d68d4742bc01345b9807a1a8a061c0c30b71108e21e84228f9314646e047c789a237822d2c45d0b491eee2638e948f73131c79246cb898e1b2a3d9c00723151e962208b5a8a07140c84e4799898e380a3c5c4d51e311d1628a91c086e300dc1b8473b8ce236fc73d44e98a221cec27584e91b0e3fba39dc51101960fd477e873b09da1e94334471382f6416407946dd9252052c4ce46c1849644ba1b6c55b06da07ea354c045070a104c8188f7e8d37146469446578cae088c1148c168caf195c1188c788caf317c11d8c628c0f3154226c5e70bd6314a0a9c39b0731029e29b8e7e8117022c0a98e0e811735ec3b18b5d014e283c14e808b164d10762ef8cca82a724d40dc850710a6215c20e8a0f06621b741ab8db50ec61d945ae8d3f1ac243bc6c081cf02ea05dc054802d0d361b0417a8152883b10742808b28883b141c538408b9532141446b80f910aa21640458aff068647447fe8cbd126a05b40c090ff025204b4034843b1d0a0bc41ad408b91ae14140458a7116510ece86780aa811726a41a7881f126a35ec3b283b315fe141c69f81b9039e031407c808b02590ece4d481b90a0e0d3c42a8859164e19441d988d7103e3ecc49a84fb1af62d2c3b18765156a1c1c69f8d631cd2073c3348609018a2a642dd841c876726a459386510372141c1a7885510b20ecc2318da90ec61d9454c87071a7e358c0e78e990cd2031430485bb1fda1076863827b04fa181c131820d1b86441a1d9c9a9164e19440dc8507069e215442c84f309ee13ec32b8e8f0a8e24d458e84cf1af62d2c2268765156a333c69f8d6315322c540e78669018a16ec13d827d083e1074130820b041a33bc1dd83b30ceb3ac45ee4547869e177c0858ccb0cf229820f4c5df02f60d3c0858ccb03d212e4755408b8876141c29287651a7e06e40e7843b0a4a1d946b1808b162a132e8678b26811710ec292876316ba029c50780f9018a022c094447f9b42283a045c9a91a1e2bc442a88590f1624d40348469163a11cc585838908ea2c94265843b1a621d8c3b38d690e560ebc2c68a53011603cc197834f0cea2ca21f5c47521c10d760b4802302fa1e420e5c50d0192053c0e5402786ba009c3c3435d90ca009c4238e5f06ba0fac3a287dd0f6e21621f5c3eb1cbe144c013835d08fe06cc1b190932162050430481cd0daa1cdc6cb8dbd0fb911fe019887486bb217442883eb004e07542a5801d0a72005c7118625031e04341ae887710e61f1c30a80e717c10d760c78f2e804f0fac72f88510a8e009c1ae86a910ca06cc38991af105636d43b28d3f06c633646fb864d1c3a11fc44847139126225441b85130c9a428430b888d1a6a3c1c3ce88830e491aa6013830306ba151c42e886b10ca42cc59a45418b9e330a1aec0270fca0d0472680271cbe0d741f58851235e0d8c4158cd90896216441c847f89b61e621aec54710b9009e2a38e5f004e21fc7e687dd10b220bc42e42258a0e2f5204ec2010d51009e2a387e5004e089426c8833057602741ae90ba813b1f9426c88330576151c1b1800f06ca005c1e7809d06bb01b48bb422587d6075400b801d021a21441b1800f013e469c23f8225171631345ed87c918890896428844b10f9009e3f287bb0f660d0401391292175009e3f287b306820fac0ea836306ca150400b802709b222041e78099043e32a476a402790a20fac72f85470f6619bc1a982250f9e21742258db50ec61334013884b0fba0e240b88756804f36d43b38d970ec62d7428384cd06ba12bc31d88351ef60cec3ee87b91d0a38c407580e90e26009c0a186968f9f1ecc3dd87cf16a2315a3e7c8510fca397c2a38b5110ba18241a084cd089636d43b387690e6e1e1431f862d1eba173c2fb85bb212a206a3ddc7e50f660d0432c854706c6003c0108539235e058c41984a3096a136427a85191fb211e44448fb91042313a3d9c6890a8f1f941b1854b0a72)) (q (ReplayFast.packedGroup 6 0x135c54e8fff20761fd43a2435d903a0c1c515817902ba0d7218bc5150d0e1734237843b0d42135c61a8311062e2cc44d843178d42145418885cd08de1a1c61a89b119d6135c35086870b9a10ec237818703722d4467584d70b9a1a1c35186a1087611bc0c382bb0fd62cbc2c484d1062e28b438989590f4a256a3f5c53b236e0fd2389c71306b21faa516ca2d0f4a28ba598c1b916622d465b48b5f16c62d2e32985110f6b1fe41eb87b49663052417c81b923e21b545a58b3116d92d2e3a18b20830f2d2459c8b41167a18c426885890e863cd41c484b10e5647c40c38944939f135c8ae872f07e926c64ea89bd1362271c3d289ce9687137c0bd81a695c307dc0fc8d0694eb0ad415886051ba10b1e15a82c694e309d451c4a61825e00e40964a5189b606745284a4da05e38b2521c5fb0c7128ae1838f3a8023001c00880e0943712cc25a8584804b0e9401249ff85523412284c9a51346269c28489a88fab2d743ea401f801a007c0b29054833f06cc0b88dbb0c79065e0cf819682d3004c00381688cf319e427e49f79e7e337a4eec45306d60fca4aec10b004d249603682589247047408a8bb6924314cc76b491f9112435c7f2491d868230da2cbc5630b2d17762ee8637213d1b1617f86c4922706a40bc90f2913b050489f489580e22772448c5170e5122060af81a490f319542fd868490e71624536484393ce27946f689e0859b00647a642b78c520b32117c843045e367c68e82b6845f08bc421cc2b18520af416082bf188630442978bf2904f0c8c7f48328856f30ac60882c917e508be15b82cd19f2002c11742b7808e0adc3ecc53704210b2e6438c6b0fb20b2c1648c931a3a301a3eccc8718d60af4641470d83721c323ebc27d04ea15948b247bb81120692042c17d01091ea611c823318d1122e0a8848a8eff141486784571e95139e4bb8a551492139c9068e69127a1d945298d3f1ce648343b38d970e561824266839f149e362c28c8a4d1b5a277c48044e789ce1dfc52a44e79476295c524897713b2144c6f2879d1ad244ac52c868709ce292a3bfca3b14ae133430b8f1514911c5686791f10f4519e636680b9017604a2189c45b0b820c4a327c4571d2d189e18387150349167e327859f0cd1172624286628b633bc43bf85f68b07160c2e445478a0e394465c451f82ce1f84173441f8c5a12ac75a44178a263aa21fad0b119ea47221a6ccd321a90b661a687ba845f0b648a2405199ee292a012c22f004a0142189c4eb09da38841fa42f383723d0a0f1c623093d02c627d864b108621e4058841703c6151c6fb82f30c96210c3d480b1082e244a0f1c41701621ea444088791086192c0f1891316960bce62d8a108567162443a41e383c6210c32588791102144c2dd86690f4e1b646c286552092105c05882f3068a1ea40dc887302ce3db47e6876d23f225720f1c4fb05e6009c18983450f5213cc0f1901b03ca12dc79f82b306b61bb46bc902f04f90ace27d82f3068a079433c86590caa0acc4408fdb129d105e34382f281631ea448c884310f2220417987a90162105c0a58ab4882f105c3438f9b1249105e6408922816322543d48879108622040dc8627099a0e7c48f80b1123a362c26c84170b6211cc44e40b18f52210c4408879099a0e7c48f87d90fae06e428984fb09ee192c279851f0b1211743b187650ece34fc6b1872b1aee19a4309860b0b7616f473c841f06d20ea425683890e4a24841c58547016220d4479462790f2210c44085131af61d946b181b91a7e39cc0a08d770ece365c395889109b213cc4fb8aae8627209c3d487db1086220417987a91c6621e41a281f70a7607e432a81490c4e185c1894925924a421457048c78282231c4fbc45d21fa07f24efc45d221207f24c3c1b90a26444c74c495189ae40fa4a7c9df185124a60fa81f70521244e6fb89368627302c5fe83131801225e0038ef490eb444474c47a9908621e444082f3112e21d427986870caa244c3d4833092272c940a88c8090eb210c43a88968b63118c2d84897908621e444088950372144c32a864b09e6350c90687651a7e07340a083311fd90e7e22b839f219d225644a82f28f53144c0a087a91ce516c628985250b621d9244ac687156d22462d8900e911f1cbc2e3488980123b6a442c09504aa09640cc8cfc9107448c8c342f390f2210c44082f311062ab4289865509e6379485087a70db239cc0a0833115fd220e43c8843110206e428982f30c9622144448883039a1ea636d87a91bc92226442887910862204179865509e6144c6f290a10f4e1b646f88e73129e050441d488585e62ab2441c1491bee2542440c2f3110219645744881910219645554881908621e428986550cb213ec32584f310ea220442686871436185c0d986670f4e1b6439f8e1916863754198488190ea144c32c864b0c2e199c3d387a31a4e1cdc44081491ddd2206343894290ff3fc4290487b9fc226aa43cc87910f626aa43ec5cf21c921ee34382f3134121e64c8884310eb185c8fe487389f613cc0f1901b10d712dc81f414d85f2053430c8c04908726b427d886b10e62134421487390e621d450948778ac2157c24d487590d62ae47d5865509e606cc6af8c2f02820cc4593487390861a1c595486b85e62c0c49c868715722cac32c88518a0e403c69f8df115e9) (ReplayFast.packedGroup 6 0x50c32886670cd218cc31780050c2616f435243dd87ba24d223fc6311f790f766bd87671b2e133c23f86bf04d6235c5948d7b0ece1cac3b18d69099e194c2318ee11dd6173c58e83dd1ee2042c1c38df5161509ae7fe80f906b605b417886ab032609ac0348d368cfb39cc333889d037219f418d46bf941e35cc594447f865e0d0c23f467d84b619f2045c08b15fd1a562a98ab480d726a40358af08c8b05ec6968d48811f023c128406b8f0e01ac3228b148d1b10e4013467d9a7e358c0e786690cf303148a34645a19616c43228a0e8c8f17746c986ef0b8a170c7c946458a0e216442a8b29068219646da87670e6e191446b8a9904be3ee419181c30c8e439c06d8ec50cfa44dc02f82948c8f19647908fc91eb91916594834106a6043c48e833b0e1e1bf47268ab51fda478414f45d587ba177c78d909e8b6319bc2c0c51d0d11036e06d8ac88ae338ac2578fbc8937112c8b5435d8b86098c13d406b962a0d740358af10a3a126c34683e71531126e57f80d58066283a035caf1126a2c9c03581c101aa2ca419cc6591f722a6206ac06b10b20ce406a8a98867301ac0e08fb311ae07541a98a530cde133c8fc87671b2e1cdc3b18d6910a6215c7718b351f8638ac8bc8e4f0b9e0ce4776864716163dc4388860b0c2615c458e85d50e6501ae19e84cf23f21d9c6cb873713520d4c5078da109360cec388806b0d560d6a035c171099e3ae4072885310ae294c8bc8e4f17ee064c5858147028601ac662869501d22c7224dca0f02e2133c4d48eb901ca47e43b18d690c9a0cf454c825f0e39035619f8a5b0382209412f8201055209d406d80d51d6220aa214c40704f90f9e12f842086bb26a449a8b271c0a2ad218bd1790c8a294a109c6090b76077e86382e8830706e40d785131d3239cc5d88e1b07cd04ce09986be80c730d426b85150d421b9403187eb0f49018e61a85150dca166c10985cd08de1a1c35084d7062e018c003800b0f4240bc094835d03be16c42c080f90305061e13e818704e90d7628a84d700c61e848178c350dca166c350871f03bf29c451c827d030f1cbc8b24063986a1a848c083170dca166c10986870b9a018c09390610146016402d8ce9148646148b082e104fa1ffa031cc350d42460418b85150dca084c0c385cd08de1a1c26b835d05c21884311842906b6018c24d85cb20c6171c38085af0fae02d436681df0525126e61a84d70d0e173423782130dca1a848c08317030e0d7431082e106b6018c2cd849b0ffd018e3fa834300c63f4a24dcc350d42460418b86870b9a11bc0c382130dca0d74170835b0852188413b86a10b9a11bc06186870a2a098c1a1865f0cf10d7628a89cf06b910a661a86a10b9a11bc0c382130dca0c5c214918101ee2092214cea30d0e172c1ae86210c4610a21aec59b09ae3d9c414918506ba21bc38f8a450e2628fa18bd1c9062e056426b85cd08de1a1c28a86a1186a0fd429985350bc214ec29b849b00921b94351863910de40a4149829701860c741ac8f088e27412c527431789ae14543508c3507ea1cbc29b8535093647240248213030e1734237843b0d0e247c32f903b062d1b960c385150d0e1a8c2e6846f0d42135c61a806d233e1c4c3f586e5105e47241fa81590a6e21dc492902704a61fd483781bf1f6520be3f586231f1245ea372cc3509ae145435087130fd6061c03686870b9a11bc84990b10c4245ec1ad86e5068641ba372c7f50dca094a3f5c6c305c50c5e5448a8d153a0c5c5454713986a1a8426b8515030e01b419587352302084c34385cd08de1c4c12987eb0fea058e09b81628feb33f42c086388fd7135c28a8735230214dc2a283f51ec2247a389c5cd186a1a8426b8515030e01b419587352302084c23786c30e26220a109c6a1186a34f410984d70b9a14543438c350d4234f419589cf030e11bc3d287eb05e229443fa8ae715ba17044d847f5865614544e78ab909ae14543d285cd08761fd48258ef915a647c43d847f5947e2b642e087f48fd730d435086870a2a173423781871a7a273c19584d70f4a0d7421d87eb14d22b4c56c8631103b1d0c1c48f5a8fd730d435086870a2a173423781871a7a273c19584d70f4a0d7455984d720963cd456a435d9fea2b9c56e8a470b8232341188c76842730d4350851506561fac35184d7103a0c1c04a8179105e1cd4586835d0d86034410947359af23c2a2d8c71f0f32290c67e4187945a061c39a86170b9a11bc21d86a1186a16c42c48b0920962c1a2d8c6310c9a16c42e98b130a1e198c3d187370c7e13445844a2d8e6a18c40c38617186a1a842e6846f0b822c1c58984d10b12328c3a149b194b21fd62c58bab046631da39ac1870d0e1a8439a85c116351cd661a86a10a2a0aec19589cf0d0e474c588432b8a2a135c7b4887707e90c5e2e9864d0a1e17041eb8baf0e6a1e7477941878a2a30d426b86a10d0e173421d846f062e061c15d89cf06561fd481d8a9c910b030c27e47f58b9a11bc28a84d7186a1b0c6bc888321261c4e85885450bfa247a195c515186a135c35086870b9a10ec2378317030e0aec3f586a30e262074515835d097a05740e29183110a1b0c44191891a2614dc29f85ff04ca0caa389cc3509ae145435082bb0d0e173421d846f062e061c4e787128f4b35e43fa91451bb11c4e61a85150d42))))) (q (q (q (ReplayFast.packedGroup 6 0x782352c6a50a590eae262843d075520be01390288feb1fd4173482b9f2a2aaa40ec0f5205243fc1058fb4869b032c1a681c88fff09fc12841ad82fa01f40d647f59c4e0b923f5c2011f691ae628686b88faf3ac47a04779821640b235cc7790d7215623ddc1c106923eda36ec1510db91ed623a92088f4b07d40f982508f2b3e5c49d47858b8a3a4a3c1c65906961774377825f14b60aac19481b1039e031484882750bb208043b8c783226d1da61a787532036009c4fb4753869e107408584bd03cd1cee5f98c39090a310a01acc3917e600d46214733869e0a5a205c34f05290ff61fe840b09f91c7613b91b504f517662ef80270bb103ae2dd80ea8e27112c50646a589ea078234ac4e7150119860a887708c9f2d0459c8e3516790f4e07d8ce2820f02ac18d41018202041c01141d384020c1479d809507a61bcc0aa866081ab03540e986270c9e34bc507464f81161a520e9c64f0c4e0354707808b0d2a074c578906b162a14440dc906b162a0a644f0850107c229fc3368a7883a7022c34a8a0f012a137c0bd80f916863cac0f08129060a06f40e94695831e383a33ec25f0d2919b632987b481ab24d459386270116193c707868b0cda343c06a466d95e246cc50783e1069e03e458e83eb03ce43840f28b15097a11dc27d868510fa2c2a327c08b0d21189e0458afe8bd311843a1872b030713540388eb28117022c4d440e1a11e09da045c1830116038458a851b21721aac5938ab510da294a28dc3032171134e1009175099732dc13b44b182fa06b20dfc15b0f75060e578808b162a12c446b80e1030606fc0458b1501c22c9c38e810b1fed06fe22d80cb037205ec28881bf0d0e2dd42e08e7503a2050483486ab060629fc4368ae2837f06e448b845b019606e42888b7316e2222c446884d0b8206f40df8e7503a20504313829b14f912c60c191d101c1060e5788a0f0306022c58a912b0f5e358c2654183964e060c32784b10d0e2d12258c4b101162c5417988d68963038404584d3162a12c42378ec1012a1a1c53f859b16ce162c2298c9a896312c458a44d381de226a258c5110d0e22f45b74183964e022c58a818315e10c5e04b918c83071dfc59240f189aa0bfc7e740e181c226a2003c0071b29038604580f101c20c5c0c184b1067e17a425d84b72036146c0e088011f72097c85c84f30646209c355852d05a611ec13a82770fa205bc6dc44b191ae2c542e580df1aae2a72078c3171a1e038649a8b2701c2235c04584e91629038618b84b10306022c58a80e11462289c2e08ceb09e211dc58a833d0ea647b43368b1c81c3060c04583170962134c594867d163a11bc07e8ec114c204b435280e101e22c2a352c33d04be42e4147903d0d56016467580a28cfb2c5433e8b6519d613cc27a8fb9017d19f60d987948cdb11042e58c4e89a71a1c0c144b183061a1c18b808b162a19f42588b1d08de2c542298c3a896312c43368a308963134c0b88631096119f619e8b75146605c435291291f8644ca18bc183062e2c9c0458b150cfa1c4c1f08af101162c5438ec1b90a22230458e4317862e24d2389c8d705e62bc218bc713062e2bc2389c67d0305193e0d981b91431060e0c189a8867301043f041838c9e060c0e083390d1113a62e0845b09d1193e49a864f164a060c593833d1652283c6bd87631ad2133c0b88eb901ca2a642a0c5411dc5193e593818301162c9458a83410cde35ec3b487850ec6133c288831106a6283c6d081b302e23ae419d80e50e1e2a6437e825f052a173c2ef864f163a162c14f8f291e911a5610083d31a95060e5938af1164a022c58a8fcd073d022e34a808b1cee060c28b8687141e368c28d84b701ca367429688d708ce2c9c5948fc30c9a2c2c1ee8b1c8d2b022c73b85170d0e1a5483584df11ae14b4233871d13a2274c4dd89cb0e26193431880e70e751c7646b8b29164e06cc3718b1c8d2b1a544d447138b9e174c31589ca8d2b24d404586950d0e3f0c0b88e77161639945948b27036619341928a53065e44a2388c5130c2e3972385c4f709f23ee2352c6a512c11b8e22786e28307060c57846e581ca3a2a35fc2e91c4a09ea352cc5b15c51a56593893518b62ad21f5c0f907d519f63438b2887bb174c39d418387ba022c28b84df0d0e14b473b843b08ce19f40c186ab0606166c53586291fda329a0c1c687165206141ad832f1d9e1ebc69f87091ac6060c593467d93a626ec4e586678c62162440e43dd87ba1a1c045c3e501162c921eecb2907ca022c5928e7707ba1aac2cd8a6b18790f761ee841986860d6a1eec935062f382450742eb84b6451a135c5bb22e9051e282865110fd022e00289a880d7141c7d7400580d6001404540e989e613dc20c400580d600142838147060609ac3858a991b6a1d940748b2684d736146da41479b6a3fb43b28d631d322c9a075d0c705d50016002808b00d5001603589351af61d943b187070a0e001446b869501d61aac59380e9153103ae6bd87671b2e141c5298317095e38aa002cb1500d624d46bd87671b2e1d946b18d3f0ec61c1c26783dd068a06e4283810f21a21a541358005164e1944739866701560504304913d063503a66b18d3f0ca219f2002c2f10d56283c6bd87671b2e1d946b1876316ba133c2838ebf1c62215c4298b27163a0c5c07480eb028e) (q (ReplayFast.packedGroup 6 0x13446d58589058218fa067c0cf1536033c54e890d017e0e6c08289e913e618c4268864d13da1c42082c001152234bc08240cf83ca0fc45088937019e13d40de885b1da6022c277cb2d16562adc28981510e990fc60008b0083cb13bc34583f1020b041432389f514262814326863103ca1e743d38d690e7e386404585151df228348718a090c9313442c487108c8f033c7fb834309ea06f408590d300523b4c17883070116191c6d88fb1157221d45554647811614340a8874d0c8b0df46e74105942a137c0bd80cf1fee0d0c8d58d2d09ea06f4085810521a600a40118ed305e20c1c0458629235a2aec0a886191812011c01d8a591f82373a1f8c8f5127624e41f8808b098e1d6c48c43f18686406c28a89510c120fc4326872d0f3a35a433885cf0aae3be4499455786862004085904c89df097c27784df0aae0cf481e832306b614b418385d319620ad40098019001605e486f81a7024e037441080a08ba7097c29f85450c061dc443785e108560a3a2d0ccb11075155e6978001140d13be12f849b0e160cf481e832311ea405c53a44238c2e108a24dc0011259108e2898d4c87d7000458243538c1218546d680d485a341643a341e98a3236b20f2c5131bc906c62e9849a829f18240b085190eb10006000910e815b2bbc5b58aec805344344ae875e802b166c61e858b0b1229ba000c3530c920d4c0f4801500020d4c01489251425005600087c70a1a00540d9814e802b00045098029002a02b400087c707c20d3c07c83eb03ca079c87081b109f605b425e84770d0a173c168814b05fa3b9c32742d192b6255c4ac8589084502b61a980ad03d3063c014414f9272052c6bf84c702964522056c0010052343c5094029800247fa00acb2f00030a743e3835303d200040c784c7036618546a28145029e143487588cd0f861efc32880ac8003000414e81e900520d4c0c788dd002a1f0446187c5053222e418282d1117500a63e380290c2a22a4286800112320a6448084ef0cca1e9c36c8783121913be2dd8d93121902b62ab84ef130e1e740568b5d0e0e3dec18c81770b421a7a0f4c7c7053a47cc375800103d241ac280864683d3000445a8615069e39ac0f4910d2036009c08288cd0aae1e8c39b90a70f82230c32288b88dd747cc3e388a9053a227c47a8615069e03e41f590e108ee24bc62589308c8f185450589f522061e9c3d1873f0e6e482c853814121ea2762168c34b0cb2097c3238d930fd608041948e8d211d00a6454893a8003005406a82f51b9e162c2c4815105a2155414e87cd057618a40c2861905ea322c604819d175200a400086af0dd62f123e6c2bb002a18a406a861902a2059c60447c7802a03522adcef70ab5110e2218d3a837f0c0c0df44898a1a122238cc08b136d131626d888c8893011474d418b89a2062a1fbc7a507ed108e262842287170d841c5435794b63b12193c4610f8d0ace180912c80f71124624401586a60054159818f0e3201ec1938a1280f7258403d87e8864f005419383530566063c2e68c350d4210ec1ab4719802a0c9c1a982b3031e173461a86a10876247c50983578a2a135c5028a090e2a282a159ca27002b0d4c1ab892506ae05ec14e801505e22a9c48e4015853a14541ab817b222a0d4c34580150f9a1da200ac327053a145428980151cee438c46688d311aa06e445e401586ae388c1a9868b002a0c9c14e88cd11a2230c30b82b286af0a7426b835306ae0bf43ed87dd113e226c34543578b9a135c1a9880308de1a2c013835710c2226a1abc35310061a2c19385cd08de009c28a84d7106e2ccc38c8356906f009c41f889a86af0d5c19788d6900720dc14e83530d16173428a84d70f821d4c3b4869b1b4e11ea193c29d06a6200c17e83271992063c4b087e900f623d2401c803064e0d4c8ff818f1425200e14e85cd0876145426b851300660c9c4018a19145a30d48de8a091416283426891f10b1217041c483d70f46354c7379102945b0a741938cc8943341ac664480386a6173414e8033064e1a2c50c8a27186a11bc0138a2d1412200c5058a0d21ca0d2c4f585cf136128b61938a27186a0d4c2e6829d00662864185832b1ff230c2513c29d1991286623a8cc8864f0d4c193868a941f162c43949e1a1c62c3a4e8cb83022a2de233fc51509ae09f413b80b7202900560af90930b9a145426b817b1686445455383bf060a028400a8cc700aa19fc66f491f85fa23d2193c515064e247a198c5ff066126ee05c90149363402412f82a9103a0a524b0c2f513e9247617a88c2895312a458744478b12111c64d432d8c46414a193c3490382145432c8e57065a0d2469781c10a2a135c32c832709fa1a6c1ef8eb11e82056448e493584be45f42098d9287f313f41fc90b0924b1404345491f838229da48ec2a91d3d0c9e821832691af03e44298dae864f19641a58326909721dc2ca469b82c21a6a3c8c17b1ada1e4426d815f1b5a212c16b8e9e909705ec6b6884a9183363c342489b81f20d3c0f284f51b5d1c36289870c8f5b18243d6477184be1dc2446c15d0d35222e19190070651220e22b8d7490ff144c1898b1a90fb144c1898adc90db02945c4437786ee1282189c0cb06263d0a42cc4f503622cda380c72f0e0121464288ab890af10cc0134855a06a221c6c5485383ea07dc14741e1896e) (ReplayFast.packedGroup 6 0x277c0c48da50f79117e9068e6908be01c43b3872b1b2e062a193c18b064d20864cb899b0e4e2652401c36b087a3112400c65103721c921ded17b07791fa630a861913351f6e512800112e50cd619a90828f8706cc0b887c287db142c1f647cd89ae1e8404f47c78f4240d404fc09f00b7015c02d8ce88f8b16244d144c98992052c0c647c3899238ec0a58d7c8f7f00044cf479d944600044b8479b916e0004453478d915a1e0e00088ce8efb466449c414d933a23bc0b3814c8ec313446f9475f89be14540af81e304f101ee2c4807a89df2cbc2778a128b3b167436f475d9336053447643bda162096412883bd0af6238a3add01b13ed1d6634d847a889f0d3c07c844f10a6035c66f474d8002268a3a3c00113211cfe23892008e6b0da43988d631a35160e2e08582889f03e409443b7889e0eda396c00113491c66019800112d51bd600088ac8ddb00044d7411b8002261208bc11702362dda028c75d00a11bae00089ac8dbf142c7d146c38a1618542638e128ce305c42678eb8858f002c02082c6857f0afc64d8ba5074a32521b3c6710d8505fe0bf86de86cb0d941b388568d872ed408b8bce8ce3046c0898bea80b301640cd8ec8846f17ec8914037846e00da2a5c37311c510461cd8480874f015c3cd43a389e634021d0c40108210b262a583670bb219c215fc2bf192e0e9c5d142bf87420e8c5d342bd857a319415f8bfa857b0af41648bfe896b12d45bf411d823a1b0a372c51910ed1b8e2fa8c3a8da3158c37a411d823a04645e7465f8cbe2e9408b8b868d731ae45ec43218642181415c4105820a096218fc5fd063e12a2363c4e713011b0e5be811b1749017602e810c8d7304545c4469f8d1a2e5411e8c6c8d1b08d41198ba684472a941198223173919c61b2868c806f0e9401b438187360e0232fc11d022a2faa32dc19d1e6519261de86c28c8f118c3234215842a1ba40fd464788ae117446f45d38ace3c4a199c21104ed00e601c915680e72684199899e80df01bc47c807311e101be03788948b6f19cc4c045a793920dac4df45a18c2a1c622cec6152221160e28790d88a8323ec895893e8a2342c420285cc895316dc32f4423831e285a1d7c0010a22144c5aa41d18a1a482c3aa874f0db61e8c0e884ed1f45073626f81cc84f3424c26b851504f107360bd81a8820b00e478e40cf8002292a056c0cf015a04145428c5b153904162c180cf015a04142548ab7039a0ebc7048ac4875f06141d7842302ce2fca1d7c1410296022c28a91c9067a097c19185ff107507360e683af0efa2aaa1d7c171036605040a5808b00c60ebc8e488c50c121cb43ce87a716ba35a436c8ebf0de23b8c7f780e51582173c5728abe839b06cc289859d039a34cc368832f16ba35a475f80e50a8116760a0814b011614548e4883b0c1217fc396879d16ba46e47f945838b3a033c05681050952160c595459d819e316c056458398b6160c71b808a8b0713bc211c185084513be7048af489532aec06780ad18b62cba211c25f067a410c1914105819e02b40828001160504160008c5b155902b6056810515350fc61f88c2a8627160c86a4105820a0c4c04580ad09dd0cc606286e4862702b4067831322fe2cb455b842316550c4e08280cf015a0cc418943f186b230da198cb2d03662adc19e825f207a0c8c19881411656144c3268d588663136c198849e862702b449b410587e202b6067868b0b3a168406780ad0c52022c0d9810520162ae2082c1b306263ec462140ad819e02b454e806311b614542548ab90c622bd419b8d470b4e1d843c68b21020a2782056c0cf015a02fc3268a850c621922056c063015a12a48ac8423118502b626f81b3075e1b8c7a184a90159168648c868b121a06cc805808b208624e41d7892b2372108a2cecabb0d1624ec2ce85a10ba5187e59d8727167d174e0458151165e2374835920b0e9e1e8c8828b1a8b43018c46e459d819e06cc2ce900b011516760678a9f0b3a21fc597459d9cee137c5b584a9165e2c4459180e70a2606cc30b84d10b122bdc32891351cba2d748e744a98a2a173426f833d2172097c18383230ba61682232c5891ea50ebe6a391348627187c6b58c2e819f033c1d7831308ca2ada175c0c505d5119606783af06260d361ee8b2a867f052c1a64313867e12a45008a030a26196c318864d0a26135426b80631166167418989fb1b160dcc81a86090282105c72e87af0b0e3be423289fc8b3b018c45986310c9a144c26a818513f201c42ce8e5d062617a4230860913f627f48e484670c8d12a619f83dd14250cfe19f8ab9067e12a4338808b1f621ae2338ce770a2a438c0318671030a1a7c28a89510686406a34fc63109aa193428986091ece457c8ae8e5d0bc2161c303467190fa232a254c33f1576144c254865b9ab6022a254c18509aa0d0c318851509ae34ac419864d1052144c80d89510c123da472e8a3d0e6a27da19fc3dd153a12a45978e770cb61454871833f15ea06e458c8b4b164112a6597865b00c612a446d465b830a022c0b386290dda0532254c63105f212a219fc33f0cb5193e0008aac8c8f3bdc5d243eb899243021d7c3af019d0f7630b8149082e1e3c3638eee875f0004556800107d6398458143898b121344230863107ba1d0c1c4872b022a0eba160c00115d107960e18d16820b))) (q (q (ReplayFast.packedGroup 6 0xbae27985191f72385a158c47d16262a5c1d187ba8307062c1048d7b0ec602340e08343150a097c4138cbd01ca042c0c141f1841235ec3b28d631a7e099c28381f10292072470e8669018a16ec7ff88ba83170824046818b10a107c6133808d1185062e10481af03e208246bd87651ac61d9c267808d05622b1c22c8e9908c62b740c591a2856308240468f9d011635ec3b28d630b062aac558826b90aa09aa0f8c20904ce02341588d7b0ece365c39587651ac6133c46287ef1d32433c0f888c90116215428c88c6831714646cb872b0c12362c0c58ad684cb099441342b18aa62332104c08d041202c415881c11f722432104c93b0412380449c42b1925608247f0893884d305442a3426784d2099c0468001117a0ac416cc5531c1605b46c88ae88563099c24d4269811a193c133c26704d2343c0d742699a1e16043a982d9011a16041a3901b0562099c6bd8765099e09a417588290a0e2b1456d877d03720f5c6138c2d062a1af2175c4cf04d22aac55881b910ed0b660468267000b2ae41f28d7b0eca34fc16c8aab10aa001216ccd7b04d70f943b38d970e561d9469f8aab155e00147348e730a32277a134cadf15820e7c56c42679a1e16043a980270412051c283808b04ce232c3a787a3127235dc49542678a0e14740458fcd1196122a104c08d1231081e046864e835f154c7028af483072aec0d88ab2811b081c04683e7035d0236046800103062ba20efc2ed238a0ba20c1c08d0306081c0008b031af61d946b187630e0e133c0dc85070ca234943f78e99018a19a40a086090b7645d418781de840f00040468a90835f1474046868e8307023424d414f840e0bba0a3c3431ffa22347d9411f8ca239543d78d3f0e12358c0d740eb8a0e39a43f7889d041102362c0808d01d6051c0a783e7023d053e23182bb0a0e01b449c8d310ece365c416411f828e03ac04684630b020d1c03587630ece06546cb814f040224e4267811f197a214c879814115ea21940dc8fad1f52031408c8113163245d48be818d06ba17142568dc3083a06045908ea70e65047e2c0808d01d6051c1a3814f12720804035876f0d761d9c39587370eca34fc23180e5021603fc0138af510c22c840dc8183161e047c131828104a2094c88c8cbb07720f1c33a411f899e08048be8277018a334431e811f0282035431682ef206a44820c0c21b0506230208fc4cd0402047c6688069028242648ec82ee829f01ac3b38d970a0e20b449c4147811a03ac2318da90eca34fc6b180f3030202340758581029e0bc41f3829b1492133c2318da90ece365c3b28d3f0a0e2ec40a381190be2064c257876a829f060404684631b521d9c6cb80eb0b02141c0a783e70ead060604684631b521d946b18d3f01d60604079c2010602141c13380c522ea16ec334866501e63872133c507039e072427681410ffa350a109cbb10ca219a4062826a841306e45d886510cd20bac18d4181811a0a6c480414f811a118c6d487651ac634fc3b1870701d6141c0dc8bb11ce63a643288669018a050410940eb8b020234075890d153a141c03587671b2e15c43b28cd7068e37fc51c80d506022a3c52d81c105b2108415482ab1036177413482670a9e082431182ef02c21f5a075c08d00d61d9c6cb872b0eca358c69f876308c6043c2838a9d05e619445d88e731d3219a406280c7028216ec2df85bd01d6001454a88550a3221fa075c51d0fa62444266893d0c16245442a8519121e416c2c4836907520e2c400408d8b0202340a783e7089e0604180820111b603ac46641818b0202340a7844f07ce23342c0808d0302113e1a38ffd1f661e5c453835b096e05b427a87690c120bc40078e3f11ae03520c0cd7b0ece133c45c88db0fce07c41cf88d101aa2154469414f8b020d1c45d9129154102362c086bf07ce24ac2c0834722520232079c60902820bba046c6bf113e16041a385070a3a03e47fe8fb30f2e03cc25b84bd030213d427d87690ea610ec342800f04161494845844f11ae1d9c034808d1f9a1cac40a8479029e215a35fc581068e1afa400c5131001016618380589197120c4af481f9f12207a45ed1e91d051e76045879c8073048401c45d38826174a45bc515139d060e230818291530c0488c422f857608ba41dc5151075229e1a18fb31ffa0d6c27a84b702da0bc46cd8fa70282127c045439d9af61d9c6cb872b0e6e1d9466b8763099e11742c48dab22e60e72416c57114ad1d5e2b88a488cbb042c0138f3e86cb082c177804104e909a632e826881e70d9453080f28d7f44a4550889e86330314416425b8296176c52c41af8c9a06e40d78d3521b20c6415086090b76096c35f439d829612243ab839d031911160bd8a72876711146668949196507c6261814b0fdd01e638384cf0a0a0d840dc87ef07660c6c0a181f100f1226e69f8e528fdf1fbc8fc4895811605ec553488d89ea12dc46b4005800a0fbe0dc83ee81d719440dc85071af61d8c3b287071a7e358c7398bb11d3219a40a080c50c1203aa0c5c07103150d861b0880090ff243488f8a9283d3182430a81e890fb05040af8c81011505ae0a0815f1abe05ac04541e983d2022a1bbc4d906ed21de28788bc829f24f4734814f01150f4e07d83d30976079a42bca7b10e638e4536483795260c9e23080710e6e1cac6cb83268313) (ReplayFast.packedGroup 6 0x6de2ee834114b6081a0bbcebb06be118c337831110322a4c0b98bc1152e18b48b341758b02031c0888303011600142ee834114b627ac377825f1c860aac0a081f081e7118c26185070a461d9439880f282e72d740ee8cbf0de20f6419d817702ea3182079c0cb0b821394079414584be073a079c4c30a0e148c3b28d630196170428185c91f5103ae6b98b2e818f031c5558173018f031c57a80c7022203ac6b981b7165d031e07581110606001404580150986141c29187651a7e031c5478d630a3a0a6c07984e6818f130c28385230eca34fc0d981cb1ac61d8c0ca870716ba44c43f7865106c211642168bb10c12186c3078141028a167c06382e905420c6c0f7825d0df21bec34b877507b605dc1c78e8881d7099c08881350116130c28385230ec6001438387651ac634fc18180ea826b00144f541118116130c00a8269197204440ed89190116130c00a8cb90ece1cdc08890b905e20c0409a808a83b7022c261801504d232e408889390116005465c84c3022224f449541118ece365c3b28d3f0ec62d740d9814b02e23afc088863c81d703ac5024015811600540ed820d000a3364459420d9f2a076c00a88c2839f436433c81ce83b7076c0458f950116076c65c87651a7e357c106808b19721d9c3958737002a0504515822505e23ec468f42258282069404b86290986050451581a500d20894242861515aa283c1d842258b3628f462b420d8116076c00a8cb90eca226c48c41db8116005466c8109800a27d200fc5390591005600a808b003e042446e85dd067a141c26181db060632e43b28cd7044a236c72181411176081e804825f055607c60708201041a17643b841db99721d9466b889f1bfe236a084c01f011632e43b281f111b5019e0848066803f005428d801e837f06cc0ed401f802a022c1358cb90ece1cdc00f82f10602404c09ac9011272162c20a401f802a16c412d826b011632e43b28cd70ece0aec1888207003e37fc0df885f10c604d200fc3410cb227fc00f87dd0cfa2432103ccb90ece24ec4338869040d096e045825b06820d6a12dc25b127509ae28d82698116001447a814b1c86284a0edca2b225205041978f270662076a133c005142508960fc81f30fe907c66b185070c2a34d20b9c173011505ae49c8df115710056045801502d63364555416b802a07c40a788cd15ea001428e816b145620c4273859b203d081e0df813483e307c400a808b0366350449541f1829e0056045801502e709a47d89131157100560b98015036f0d1472641738116399c49e8938802b022c00a81b7105600540b98af6826b32e43b38d970eca335c69f876316ba06cc261814b0a6205c475f863d0912176c09a41bf8b1214c41ce863b1c7905ce0458015036e32e43b18b5d036605cc18181bf119a025c66d816d1e2e0d6a0dfc08b19721d8c3b3872b0eca335c46683030c6235a40ca8aeb0fee0c4c1ad832f15de2bb4876867682e7022c00a81b7057606fc1cd84c319721d9c6cb876519ae34fc3b18b5d0366141c420883d1256052c29881711d7e11fc31e8489026b18340c681730152472c01886ad0dfe1a4c1528134837f022c00a863112560e7457541b7829e0056045801503e2001450a81b7000a06fc1128005062e27d40a887130f1106fe002850714122eb430c89f4836f06dc65c8d730eca1b741f441b78372001428381b7040e194c0df826919721d8c6b487250ff20f5476689fc837f18c4002826911e60e744fc401584ce06fc6b988dd1ae605ac5158831002906fe0028a1504ce022c00288b5098600142838631037e194c181835b065e409421d86310f56112c50484e1012e0c5c84d8e63025e2024814426784ce022c6b9879484cf06e4045800504ce350447f42678372022c00282671a822262133c1b90a0e194c0458cb90ec61c941ea87670e561cdc3b28cd71a7e35a400283ef0ca618c43fc8ee111fa173c766905101fa23e42a0838708a236aa112c2691165081e00288b30aa622620f8cd7304d22aea0dbc00504d2280a0adc00511e9053e0028a048203056c0a74067872e019a002c0050f0d0236265827c800b04042c08005219602340db81f1011620fc0bd884d09ea44543b441f182a21e2423188cc836f040400290cb036e2aaa080c08d000a05ec2c0834703ce07c4181842f060e0bc4072884d037a13ec27a8507099a081c04590ab222a089403584631fc21d8c430837d032a04043b5841f1641089645c88db0413162c30b8874840f1c1432241f18b020d1c1ad41c9834a43cc01e81b0836f00141818418836b2aec7f08b2e83630d0c3ad41af95ea2d8457b418b83f214ec0f9854d0c4a0b9a064c53f12423c22046d1d1000b03240c5808d000a22f400082d883170004002892c8193081c002c08d019202c400281c11022062c7028208831702340648005016207047dc8a84800b08240d78209011a00146bd87651ac62aac55c90cf1561060e6bd8aab04d62ae2064c2091af603240c581c106861d8c0468a9d04be2cbc4138cbd01ca042c0d88b208193062c0e08343041235ec3b28d631a7e1d8c133808d0a0e14740f88183029208941f5876d039222fc70e86690c121874308808b09d606dc0da80c5019216ec23185bd05d60ac476f8cbd10d50ac60ca80e502160ac41db8427084a21a443385d10719)) (q (ReplayFast.packedGroup 6 0x296c00f8659002a01bc1788671109203940a08129206a27fc26c8011149a0d5c6ed82d706ed01be41291ed05ae0b5416984a3093e3ed481d856709b234e2035d0b90059007e01380fd003d00b60358005142601bc0dc806b005a01d458c891711b501d6035806f00ea02142838db50eca34fc6c08a9d028203bc515837d1bbd02162838db50eca34fc0b5407580ea0c0c00a815f09b606a40b68db51c9a1f543b14075805a01ac03a8507010a36d419787671272236c6cb9129105901d603586f700de00b400a8507010a20d42668db5065e03943b38b1901d624e439b8d9708ae024417883011b36064c1be8a57028201d43b58641161e18b430484d9157a127c59084f31e3e10fa048c06b005a2c646da8765153a115c398886510c2005428380c714ae034c5878589012202ac590409184020f5c40983b31c8a173c0348261052e45ec04840d3840221944308abd01322c84128909907ae164c72282631b860602063cdb50ece1cdc3b181951632141c3648fbd1f06176c587862d095618240a08abd1d3a2c842798a6680df2bd4035c0c700de00b43bf806a818f0014502806f818e01bc0168fe10efe2ac2063c06f005a2bb45558079a41a1ce43b2406f80de48343b18b5d06060054553816d020101be016806f00f21dfc49840798a3a194415d80050a0e133c0b88d7b1e2a1d8c3b287670efe34fc6b18d97152a084c33486130c16139c2de8e2b1f7a18cc03c406f925636d40168aed0b02368419781710ece365c002851d00de44a42738e2b119901be0878da10eca1d9c39b866f000201bc19d870f0dfa0a7a037c5c108ae005428386c91f06176c0378aea8157177c14a829704c60984048821b1bf501be30484d900dd024610082191bf20bba042cda10a0e1bdc4ac88831ef501be0a08735094101ae0028a0a805b01ac57a806b015606cc037802d002a2aac042892b09b636d430b87650ece105c39b872b0282118c81a846515d501ae00a809109b6031c055802d0a0e034c81a81411b0234fc3b2806a81a7043c6da8767161e19ec39b872b0b12041c41c409180de034c06380ab005a005404885531271024628c892702e2024441a8ad501ce17e2069c0ab00de35cc0da40c7802a034c7f0806f002a060c48c40ab829e001450980ab01a60052055c06f005a005428c800510aa3f844fc845f11e5024603583270ecd01be016806f002a024428c8dad0c12057c81a84db093a0da40878db50ece19ec7a78b0e812301bc01680150a32099c04886f7106a03940738cc51641024600a8db50ece24e41938b0e80df00b400a806f09b6031c6da8767002a136c0af85191b5a40d424e83690c12118c7a78aea80df00b4002851d00de053c4958d7b1b4205c43b3832f1b2e38ac89484e680df00542c0802d021e1464283885500de02ac04884cf1af634940b88765018a3ae469f8d6301ca084c05289d081230d144978589012102ae4868d7b106e1d9a048d1291bbd01be00a802d10aa00140878507026a056c6bd87651a7e358c109806f10d900b60488af501e6024401688cd099a36cc3b3872b0e6e1d9469f801509b604240558d5f15d60504088c45d08c904262668db30ece1cdc3b18b5d002a136c0f4815f1a2a04067bd832f1c9903ce0a78091802a00b426d84cd01e6024446d84cd1b661d9c39587370eca34fc00a84db0122141c08080ab161e162422e8d81020f05047a94101899a36cc3b3872b0e6e1d8c5ae80150a320c0c6d6815f037e2204304903506fa01a431f8b0f08ba3692079c0051426005401680d389b6031e26680908157362c8db80d2805b031c055802d119a36d43b38d970e561d9469f80150a32141c08080f315d504066da876316ba3afc07281710ece365c3b28d3f099a005481a8473028241d4373818c818f00b449540ab800a2814016c4cd002a031c6d987650ece34fc3958d97005a02ac0808b0f0c8640d2080c5190a0e03ce0798d5e815724e4016c0c7099a36cc3b18b5d0eca358c69f870703720f9400a84830ca22ec47f08e690fde00b430581011d7e050c055831b054e1c0c35b911c820300b432887651ac634fc3b18707037202ac099831a818f00140638a1281e711742c481fd099a0622063c4cd002a146400280f31b6a3f8442a80c71cd103ce266801507ca001442a8e690fde18240a080f305420ba4180859b0d4e30f2079c1b91b6a1d9469f8d630ec61c1c3288106818f1fbc3b388f313f21cac6cb89de81233c543d687ee810b1f2c6bd4015811600547ca808b002a19841334015810a2ae406380850122040432c808b0986141c00a852303660cf43b3873701e604242ef8f5d0c5a18d4088825f111504465448bc11ee62a1a084c659067a2a1412f888b0c6a3c8455941018122031c0428abb011606cc26185070a461d9469f8d63028a2a12048c109010b005404581770366130c28385230eca34fc0e58763018e04442c08659068219bc0ba82a306060c44087800110c6217c432867b02e62c842ef8f5d097a18b40808b0f1ee62c647d4814119ba021404883568203219415183030a0e1ef414d860914ae0404033835682ef099c0bac111018e16040ba8015011606cc26185070606148c3b28d3f03961d9c39b8763000203cc23183410cde0c447218ebb02820d7c0db8819152a05dc0b98f73152d) (ReplayFast.packedGroup 6 0xbc428288e5200625ac0dd8d65003e1b243b1806913462d740eb8abd01ca269c01c86d302520c644d2414592d614143b9410b861a051401c80ef00ea26ac4c889ad1346185c28282f680eb00644cf403982b605cc03a815b007200641788a4902ea05a40b6880f101a295c52c8fe70eee022c1f889d9065e042a0b6c16d02b505a60b480e682eb1a1c0ad4173860205b603a816b8d0e039a03ac15b02d60c1c47287f10032267c3f986ab0a2a135c1ac806d135a1a1c30b89af20021ddc3c5896b0f1e1d6c6b18203205e01d20b5c03912ed05a6181890082b700e400c815b005a053c0b4834d00d9017602e8b4682d300b452a415b803200e44bb815180da267c43d89ac829f053c0a8802d126d0546016830714a9053e4728145860e25da0a1c4cd0b16392429341358a1a2b145a4861902a218c422a4039807204ce14d88da80730a6c01c410b8eb6031e105800909ae14540994039803200e403780c701ce0d6446e810b116a00e417886c30116135c28a881706c61f043ad8009041604ce34d80d282170d648ac8c3681cf147405640c78d0e00e2048c32105d9021619b896a80eb450c332406f853622b202ec94307ba2b0a01cc03900b30a6c46c4039803200b44d68039060600b4282805911ca32d46cc857080b300b4456403985e200b414d88b1115e3a1c45585051bca37a48eb401980de0cf4570870b04be0c8c02c825f067a0c8c04282d304ea039c0378ae1028609dc02e80b3055202442d480190cba042c06d91610bc1006617880e70072006404280750116097c19e832305a609d406280c7130227940cf8908818f0bc40738019028600e404280750116097c19e832305a609dc2dd850b0266031c09a898280730cf412f83230e162b84037803900b31a1c351805905520b4c40e89b104ea09dc5a690ff0b5215fc7f185e080b301bc19e825f207a018c19180e7061a137c83580590a5a048c7ff90df229e408201cc33d04be0c8c03780e70286006404282a905a609d413b805d016600e4048828d2249024612f8771226e458406d821c810b024400cd0cb00310196263887080bb0a54147857f0b52019484585e119ca001a00cc33d04be0c8c81e806f01ce0c0c26f80190a5a021402c805d16d610ac3b891370a664584885833280bb043402e907302d2069a02cc303052a0a3c2bf8059211621bc0b48f4682871a1c0374135a2aa381a099c909014e242a084c08b02ce3dba083d0010e790406202842881ef16dc4c14019838a006207ac9c90b822752079d0e31109006600c82648027004c15a40c784be0bc403a82d3011609dc28585bb014f18c432680a680df01bc34440a78c2a3c3439e409181ce0c32037c6590f760d0412f83230cb23ee40e181c50bba01bc0458a5b01ce0bc4053830305560b5c16a82d30ee2176413a82770bbe14e40628385219a1e140638091169a41fc07980f5120e278c0cf897e81eb1a345f840f3802a25dc0458bf1046a03d2063c0072116470a053c3410cb23ee40e1825f064601bc2ee80e705e218a415a80a7018e03cc52a40c7818e3f5462b823d045a2e3c83f8c1e818f162c06340f58116005465c87670e6e190430a89ac81e700544bb40c78116005465c87670e6e1fa4320409181ea40a487f820f1f6901be32c834101ce01bc181825f010a040481e80ef018e344c13a85d304ed01be03780e701220c32037c0e7061a0d0403740eb98d60b0c64140e781ce0d643558307060203da073c0eb1356039c075830700da0f9c07940e781d60c1c03680e7135603ce47289ad1cfa26ba073c0e701d625aa073c3410cb203ac18383010d560bc412f8101207a039c26084d913562394079884923f205044d185a50ecd03ce0fe89bc81d70d6418383010d5603dc0758301015a196407980eb060e01b418086ab04be177408087bb207a222c0738a350a6e136430b8a290b2a47ba079c0eb060203cc1a080ac81e703ac18080f3015903de821900881e719643fd865901d6040432c830700da0c0435582f101ce130426b80f31c1a2caa079d1e712c503ae183806d05e203cc1a080f7060e01b417880ea81e70c1c03682f101ee03cc183806d05e203ac32c810184be3ee40f2832281e70c1c03682f101e603de00288f5099e001428385230ece1cdc47a8e0b095e1e2c50940f3860e01b4178901123ce24e2075c4cd1b661d943b38d3f0e6e262449c8fbf1b6d039e8208d05207d034e80a8186818f136c3bd8d130942376c0ae87d91961021626d825f207a0c8c04280f70bfe419c891871d093a070c13a84130e01021681e84db1a26127c3bd80491e2209d404282768157178c38040118022146c0164075867a097c41291ed05ae0b54169849f094609dc13a84d90ba5004628e8011005a0054283806b05e2024403a851d002a00b4008806b0122243428e8015005a0044035809105e20cf48948671109203940a080ab0b36160406385d5206e1b8c61e40c78b36147424086471e7a3132055c0151b1a037c4e888ba81230cf4385825f104a47b416b82d505a6128c344827504ee011432c84fd010b104c2f14011805a0cf403582f1005a0054283806f002201d6034890d003f133c0b886cf1ac9004603583010022166c00f89051879007e0d985071aca19c43b280e51a7e3622008c015005a01ac0378581121a)))) (q (q (q (ReplayFast.packedGroup 6 0x17605380db0d0e017405d851509ae147400f801906b617341a180f5013e002410180d31112435c06e870104f60a144e88ef7077e03cc18f90b081a7002428a84d710764724849914f22b641b432489bb01a5027e2e684d71cee2dac07b8889112e3b747e986cd021a027c4e88f67080e42c207bc51509ae20ec8e4909320ca461420284070f8e034e12b827a8177147405d808b0212267c78088e4817702b44c8405d81b61a1c053851d003e006426f808300ba388c28a80f5017600240f98205040609e40ab802304c2034c07b88b707ea09ec8ad89ba81ef147407a809b0d71034e28a80b320ba1c0413d40bb8a2a388c00c84df010639dc5b584c5233e034c0ab8023148209841ef827b0a223d9c8ad9185073213f40cb80bb13a103d605688ac81a7173400c9069212605e420284071e461f2202ec0db00320d6c19786870a3a022c28580f501a602b44cb805d133903d606d84df0d0e147428b8e7716d614b421d80d3015a26744ca86671331034e06d801906b60cbc343851d01a6050407a40d380320ada055c6b11b061f92004c51509ae02ac00480d281eb022c0568058813f145c1cc84bf230a18e430083f88127007c1008019012603d426b8515018e0acc42585770af6027c12840f5803e080400c80f521321ecc0828edd211e45d207ac201013a3b6407883ad0fd5024e00f820109ba024c0638e770157145433f80ab030d024e00f8201003203d484c8093067a097c80487e101c103d600c809d067a402419c87ea8107020c258405996c226ba016c059005903c6177813b05cd01b60af891280d705c43708d970991007e00c801f00d60d6c343832f00da029c1178a4914ae296407a8a3a80db25dc035c019003e01b403580f1014e0d6c197834301ee0a6c46688dd1c1222d207bc51d0536228445280f7114503c6035801900da23944d789ad0c9a0d6c19780f080d71a1c00fc01f14aa0064035801f12ed016600c9176803f029c036801f005a016200fc9ab11ca22b417f801e80df00646e4406d820e0064036868706b60cbc28e806f014e0d0c08fc9db13ca259c07b89e6821721f4056410780de029c00c8107005a2cac5088af302160cbc1a38b2d015a2aa444a410b90b62174579901b088a130426d808b19021c140a081c9156d01be083801900da029c0ea806f06b60d14197851d1492296407b8a56820f01b44bb406f8d2a00b4363406d8032036c28e835b068a01bc099810700da02b2083c08b0b1618546218e81187903de289811f015903d6289811e81b70f8c00c835a814f006485c406d89b6057c3af80c7206a0b6a032c4c70b1600e202ec6150b8242da01cc6310c2a3304757401f996a050c3b384af227500661788019003e01b401c86ab00c60174110814f00ca00b406d80a7003e00e435580631126051a053c019003e088401c86ab00c6053c178830100da0c1c02e8065005a036c57980a709b220cc0a340db82921b5c26a8e5b1421019600c801f00721aac031815080bb0064032802d0072007c6f186ab00c60c1c036830105e201740168b2b014f185c427887480cb007c35585190072018c180801906b21a2405880a707a611a47658064814f009c4d683590072007c35580630d12019421d8019133e08840a784d500da029c4d585210eca358c85440a780c614144d54065803e0c04058803901b2138c0968131049209f413a85c30b8a0a1c720401f85e200e400f8065014e03d406d8063011603dc0a581b90a1a018c3439085150620146ae866d10860f8453d40f7829611d406c8e770b3604b4098908500aa21cc32d8bf481eb03d44bd80630116260407b872712f903de031808b1b3a1a1c25b80f713060cdc7fe896681eb018c0458ceb1cee1a1c27f897d1302042c4c140db92ee1a1c0b440a780ca00e400f806301160064178897900ea240c3438a631fce299203ac0ef20d62974531872714bd019601c801f00c6022c0328075014e03d40a5830305e21a1c083908501b62c3c3658b1881b711d406c812d02620154051820b01b60a0440a4107837214346758e7709e242147668b2f163219b459040f586060bc43438fbf1e0624e2053c0650072007c1788085935a1a1c80080630116142c30a8651020e0db43c783691ac6198c2dd80a70d3a1ed407a8673010a0f8428440a780c6022c6758e7709ea03d43398fb3010901d61868039003e018c045851d01de41ac31480750d0e02b203ac59b10421a7430c8ca680cb00e400f80630116006403a899f060600641788687026a166c0a2850d128e251403280a70b76113209ac50d1cee04d40a2caf71ebe2bd209ac947127e2514085c5c1014d01d601c801f00c6022c03a830d00c6006417880ef0b3618a4343813503fe3d5200fc6890032007c0168a550072042c0a283470ea61e5c7d98ffd004e0dbc27d84bd0416035c3428275050620520a2c019003e00b459580190072007c016810b15e606e418182f1126e284426a90850b16371c0458c3d0282166c81a8abd162e21dc58f410b803e042c00c802d1655042e00c801f005a0bc45798209156d007e34489ab135a25dc01c810b003e0d1c17887f30fe20dbc2c5820b01ae09f42dd8753028e3ecc7fe89a7011613ec25e844b0c2a1c6a00fc075003e26b40a289aa803f042c00c86c700ea26b44d583030072) (ReplayFast.packedGroup 6 0x246a0dbc2ef0fca06d2045c08b159d06d63a381b180122ab20d7c0c3206600820d6d0d51d4227720cfc5150f9902ae07880aa8087010c0cf405f83ea017a07bc1f701ed06960fc85ff00d9067e15d82c6832f002434741678fca1ac40b3813b208d065602a801c822f248c08b8ba480bf02cc02f8022822f248c08b40f78aea03da0c9c1930be619920c9c7a30e6e17d432040a38736028a0c6cc71074a2e6a0c5c0750d090626184830b033a09520c3c4910c5103360668bc4830710241fd404d82ba01320c0c09920fd05de11e87a882eb00044d3401988ae112c00c845708962d3a0b9c157004505c6004868a82db0b741698e9e800b402400240f581ea0012046c08d00090406080800482d7077c0024169a2ea00120adc9350009036e06d800482a31eec002414f87ce001204ec09d000905367228004829344dc00241479b26001205dc0bb000905162e18004828709cc002413584da0012099c2710009047e131800482370984002411184020012085c27d0009042613a800481a3034400240d781ae0012083c1870009036606c8004820b31ec01141038af6165a07bc5b500d9003e007810281eb003c52040f3801e1d6a077c00f1d49038600782d081bf003c46b40dd801e1e4206dc00f0f09034e0078eb0819f003c64240c9801e0d5a063c00f235102fe00783f68177003c87f40ad801e4172053c00f1a11029600785d68127003c6fc4085801e37f203cc00f1b8501d60078d8e80df003c670406d801e153a011c00f0045019612f800480c7287c000896c80bb033c4bb4059850204a201cc0390012211201cc0010fe1009e2718004804309dc002401d801e07dc7cf400f8012003a00bc69100130024002401584f60012007c00f0042007400b884700023552008c01f025100164c28011000a02b44c280150002016200aca9b000b261400289eb099a26140008a91002a00446d987650ece34fc39b872b150a3e8448684db153a37dc70e814100f22a5481a811115250046013898500022a4454d800513d6004454e4027930a00e426f80011522009c05f8a9d0d0e2a7c318872717822a5439b8b6b0e862a5a01cc0011522243402e86310071017654e80271bfe335c3c78bc1017d00e63438a9e804f00e4013811b1522018c45d402780ca01744b4805d004e019426b8a9d00022a4434389f3017e1934318858907361344388838913d201bc4f8405d804e14540bd911500ba1a1c54880010fda1da202ec0270a2a05ec88a90ab0a3a47cc548805d177a02b202ec7ed0361009e05f805d121a2a74013868b00e216241cd810f00ea01b42ad832b171901d608780df0b96263c6ab8aa280db043c06f85cd073611ec038858900ca2a74318806d0f623abc778832f0b9e44a42ab859b014a25a44f78b8080db1454193402789ae2dac54b84d716d6009c54e868b00ca17a44c7882313e60f740d8869b1519019602e806500da2612037cb6b1a7901b608d8a91017e13441cd84d7153a2a7c32686310712162454b871116d634f4542406580ba046c5488a9d130a06cc4868a9f02e2316c3268631150a0c9419785ef225228e202ec11b00b31a1c548403981162a44000898a805b2d4c00089c4803300044e0400980321064004401f81fa20ba004c02d0012036c031808b0a1a00641ad832f003e01bc01c80a700ba3f5c02c820101ba050406486090f72161c129827f22fa09dc06c915080b30024031808b0a3a006402c806514c6047c704890880cb24e43628a1280bb0cbc02e80dd028232040d7405d80ba2aa40328b610296240a02eca59127642143628a1c80b328dc4b286c5150500e600480db00c6022c00c835b065e007c037802d01de41ac0538039165e284c57a912b0f5e1ec466b872b161e0c4c58c403980120064031818b0d46074c83580ef011600e403a80650c3d00e600480630116185400c84df035a41ac0c586a30a3a042c3869069034a0a840bc8dcd1f1e43fc130914f04f500b60538009003200b41ad832f003e018c045806f007203740a08059135900e60048063011625dc01c805d133e0bfc042405d91de019447640398012018c045897701de41ac34e89ad2002142c30a80650b4e1ad2016c9ab00de160200fc0db0d0e14740048063011600641ad832f003e02b4263899b133a142c30a8039216e162c2c485c112ea26546f18996803f036c343851d015a0024031808b0c3200641ad832f0c52007c0b3814d0eba18c4756850b0f3d007e00480630116186400c835b065e03bc835801f137a312c4e3401f801203bc2638059028228ac34e8039135d002600c8419005a0174343801f001213bc49c405d803e024c016401f8032007c02e802d0402029c03680d28127024c02ec05d02d600b202ec009135900b600489ad005a2caa004c01901b6029c02e801f040202ec03684d7018e002419680e10b9a39dc1de82b3234a015c76e40e18402006417290f3206a04f48d282b280db135c03640c98402147c1b2803b0ffd02ee06d80a700ba034c00f8201003203241ad80dd1c8e3af405d8edd19e645ec13f83650a3d02ee00c801f06b6037473b80bb195e22a413f917c81bb0804070809d2339034e00c818b003e080426f86f31226020c0aa80bb16d6009c0118a4104c245f205dc01f04020064269914f22a23c2204fc2f911c9)) (q (ReplayFast.packedGroup 6 0x14f406d8535002e173431280dd00c61e7413082110c2a1104628400982e2002408480210b5604e40a080070b5a070c29a80c50b7613f4201802900860a547ec8277024603e425a801f038a037403181ad0f39010e003834f01ba09d2014c4950709007e28a8016801315240e1802102120104003801f052602ec843821904760172003c1090042005c13c81c3000e05c416685450b56060c15c85490a6a0314205834f005209dc77481910cba3f6426e8b43212612d403a81af02d6010c313820104ae00240dd4007821209e400380210a7a005c0df85ad038614d40b28295016609dc7748191021a424c8e381c502e23f640f684b90c5a3d1c0338431035e0bc4313806102e61edc38b820c82cb042413c82cd0a8a059415c834b02e10596010810904f209ec0b88017004204241a58165035617320b2c10904f2001c1668545004214f40e191411e120bb4020823102ca0c14844427b859a151415a81b522ba3eea13cc145004109de0a2816e847714f4685869e846301042a285490a7a02cc00f80db195d019e12c805d00ce08ec3d48231173109d64b58001041106e60dc8c4e84270f3c0e24019803200b4220821300022732139c00101bd046608c8bba84e32e2461e83a5187109b6085856504d108de0968367037d089e1428108825304a4113405980b20a04113c9d1037d085e2b98227042d08ae03c81968373179c64f4011846608f41158c11187a004460c410582fe0412045c1c50e8e022c0dc823684d7081408881e484d3042c8b28108810f021c0e2426787220712028c20500a230aa132c4dd0389098e14381088423087c000896e841b23a4000820e8417093c10241738416084419f820c801300240b941638012058a019c0090065003e004800e83b700240ed41bb801206ea028c00900a1018e00480628033002400c402d801200b20b5c00902d5098600487da84bf002419a425d8012108a12dc009075d01ce004807284af0024568425380120c22120c0090fbd08fe0048b04846f0024565422f8012287a116c00916ad0896004894c843f0024510421d80122bf2109c00916b108460048b54841f00244a5420d8012254a105c009137108260048a06840f002447b420580120c3a101c00906a10806004899283ff002458041fd801246540058211225e0b4c87d816a83f31c7c12a805c83e30774209802683df310c60882cf17e5025e04b81c483d30afc0e6c3cd0389026e04d81c4833f39dc0e2418f82e239dc014414f9eb2071206ec009031d00a60048029134200240148b03029e00a406e819f038f002406a90851259067e00b80dd01aa053c32881c51902185436f81410f46073439b82f112a90376014801701ba002428a817b222a21143b440df801224b206ec00901ba00a457d801701ba145426b85c1187e22dc39785c70a92037a06ec0170d42037428a84d7069e2e240cf87a1097a3bec0f340dd8012005c01486a1119e0714038892c8053000400b814f0dd619440e387f10f8a03741a7876900521314178859d03a9037600087f1038a26942e08727187e26a414e88b70a2a037445641c7800223940a786eb0ca2000400b81c505fa1f1414e859d115a26a426b85150d4217344d2843b0e29037e00b851509ae0d3c06f81c6829f00240a781e915d105de004817683d3053c3df41df802a04240e5c5690b8d07163a681c4838f002426b85cd0d161d4c3ac8768838b002457c41c180122c0a0dcc36b07ca47746234075a2c245442b2851500ea26ea0d7c40d059a06ac1c283ad22a21cec70741ab881a005c294852b0e0213ec4dd41a182de090c14940138026087a02ec00900b906260048afa830f05e40aa81aa830707041a4832882ef0b044cf417383be06e457440eb81d6301a0b1c2fb05fe239a0aec0d50a1a1ee20abc6b10395033e26d902f019d019e0bb80668207340c6eb40e381a642fa066c02f0199038629d85490b8e077205cc5f30be2326a046c04d09b6020a033cba1046a2e4a030c009134101360ae8172808f01e4342403385ea2682008c2410205003e170830905c218a424b80b1009a003c00a80b9008200e4010823f046e0c2c0ab802303421a04147400f85c218a424b8f6722be02c40c380390aca01e4023834b069e0c24185819d0332055c0ae84bf00ce0044019915d13a2003c03083991cee1a42033c0b90d9a008c27e840300ce40ca023c2e122be00e42b28079209218a4026818710f2171c3488047081a1732023c2e1021216e4297824b047e011c39f828f0afa12fc0cc8162809b023409982e10c52125c0718187007203843b48d790076013418540e185c202c4046856522be18a424b8187023601942e386910d9a060c29640338f3600cc467408d85c218a40c38039011a16e40238237026a046c185819902ae12fc008802300c227443c6408d85c202c431484970072046c03280e106120c2c0ce815702ba042c3b48023038e023410c83fd03121f3c0d081c50cbe1e0a070c0650236042c06c80b100720c24185819d0332055c28080e1038e019c0d784fc8183030467841e580120c2a0efc55919a618f20eec1f303ee00820edc9b3088226d20eac0d51351074e0079139004507260e481cf85ca06d20e5c2e70369072615e91b0838b1ae445641c38b6a16a401041bf8dea002446741bb8e8e) (ReplayFast.packedGroup 6 0x5c020807d00f602740008095043d0276045845b1875025600b804100f6032c0d980950116010a04ac0170b9a035476180ac80f701ec04a801680f701042308c3b00d601ec00b804308ce05aa04ac19f02d502261a5817680ff12940b5406b80fa09d2020c0ad002e010413c811f002e010408b806b0e4e0352035c017008209e400980170a2a135c0888007111e1292020c06b00fe04bc00b85cd015a0314000801300820c1406a81d10296037a020c11104b2010404e407f815a01fc03e8095002e1734034808901aa1c9c04b406b826201ac04bc09900250226000822f041a1f0c58a406b826201a409680e5012e01fc00b85cd00fa022404a80170b9a00040358b15045a10f461d406b800203b4082806b1d7d0416000820f10060592076c21f075608ba044c2a9047e035c098407f802e145c29684b300fe173406a82ab053e02b470f861500fa000410f8f0f044901fe07e8ce480fb051c03e811d0242035c076805183ba034c07c8105025e01fc04480508243051c08e80e081db03b4068812c823b005c0a3827902d601f425280ac80fb005c0a3807d023a048406a902302ee04ec0f38170824309e426b85150e5e048417180070b8d048608b82790702207c151411d828e03e203ec07d0159038e29684f101f610cc25d86a480fb051c150814700fa038607c812c80fb051c08e80170b9a000406880d7024205fc070802301c601f40e38176828f04740b584e90159006e00b84d70a2a006c1c0413b815a120c00081c6826b080485841298402424a08ec18f002d006e397856f00420154085400d8036003483b8026823301940bb40ff8cbe047407f9076812b02540094115828e05da00cc0191875032602280c8821b03bc470810c817b04645c440af83de04ec7dd40a3838a073412a81811e61025e07e812c807b0084209810880270174008c011007a004c0108b89203e0884368918f00af06e42f685f318b1004e80f82210476015c5c48013203e0a6c0938221219a02bc04b820480af407c110829b00ae4334009829b014602be0578229183a17b460d40af959a30ca051cb89007a004c092829280af407c5c4803d0212088411d809704d500f601e8011171100f601e80131029015605b9076807b00f4110901f047606b201ec221203e04d401e8de700aa158c08a8057017a06548c7823680af407c11080a300ae02ba08ad01f00aa00f409a81a1046e065480f8de7017a088402840bd82aa05e40d44055a03e379c01e8221026a158c0948115035e068411b8055032a02f40b6826b03fa025c27c898d0219045601e81150336015c0514129834609aa08ac563015f3f2c2cc4035874e028a009d01f048e08cc1108035050202bc0098114806b08cc1108129026a2e2411c8c2b002600d2119d01f046600841108d2284670a6c80f8221050215ec83f823304760a2e08b80168467197c097401385a6270c29b8533002504565c48239185502be14482b0806b0ac41448bd905620a2c1598b890252045411c823d0466035c0978035184a303c1478c20806b02bc6158c3d188230442d1857b0892158c8ca86c10df2166439180348567091c61e828b0bd63102158c94f064605da147c57b0ac646543cc82050b320a3a03bc2210b1a08ec03b8b8c8557099406e852c814b029421842a9807e08fa153c1170b990a960038111232d064e0c98ca081430e9c25f80a103810a8e07c80d702510a8607c812e853f09e4448417b8cca02b2044c07d011205ec07c810483cf05ec0f3428f8012025c0d341e7869e03e40f3427d84ce10da13dc1c5200a0842087c10f100d028608780a0837f043c208410d821e043203bc10f00ed04c609881be825b04b40df412f825e06fa0e1c1c3037d026604c81be810302040df4097812e06fa06cc0d9037d09e623a81be84ef11bc0df4123824606fa092c125037d049e09381be81fb03f40df40f981f206fa03fc07f037d048609081be81f703ec0df40ed81da06fa068c0d1037d035e06b81be80fb01f40df4089811206fa130c50f1e09059e15d816681430e6c050425d87360e0a11fc39b06fd08ee1cd859a838b0f440e2423187920712108c3cb038908061b981c483db0dd40e241c388da07120e0c3b50389026604c81c4837716440e241af877207120d6c3c7038906ae1e181c483430f140e24197877607120c8c3c10389020604081c4830313640e24175872a07120b9c393038905ae396818882cb089400088ea82571bb411f411f8002062208bc1c508ee06fa04ac095037d03ce28a800106a6185c0d840dd88e2071205cc0b9187d036e08b80bb825606fa00ec015003a04a2056c9ad00020702045c46b038901d66498c6b058a320a003c11f000d018e73b84d70dca4692020c7a504a23e1c14482810436001c020805f027603cc1aa80630646253c12e40638f4a00842ae806d00820944056828d0166043465784030c5619540cb404382ea0872014cbc71766014c5e1401f9fba2e3a004c4e10389001e08480210a7a15242a281c3000e00240b880db003e102c021801708ee00a2021c1c3003e0a4c003853d0a921514010810901b6002429a8043048e41fc0c081a1002e07142e68625211e16243f2808a8087007c0978006805307143a280dd00c61e743938260803f042400380f901fa048c2a485450042))) (q (q (ReplayFast.packedGroup 6 0x54042905700aa0e0400f80270212089c0c081c104fa046c07780c30456034c01185150021021601f804b00fe0014003803d03e21de408d80d30102093c0378fcb218601b407785fb0c06055a040c04b0065005601f804b00fe001404d905f04ba33fc0fb811b0bca06440e08087081e0ffc0698023002306f400a400d80be012c03f8005001a026c1428011007e417c67f85e5082608da008c00501360a1402581f9003200444eb40198096001408580650211003602f804b000a01740068019007a0a1400880da80330014006804b0032019402b401982120a4c02280b320ee03f42e6801880cb04cc14280da801b012c03f8005001a09a4002800d0212019408d80270216012c03f80070066093c03780810d9a080c03c83a71a06024c0584081849e01bc28c803f093e080c03c83a70046072403ac13d1f960692006c04b00fe00140038055007a104c2008065050a179421a824f001a01be246848f036d003610081f1007e080c06c8079074e03d408781791f96003202ac03f009601fc1c0816f01320154149405f800a012c035805f000a09fc003804b000a01fc01e85c7004101ae022803f02120a0406d405f80ea01ac0fa804b00fe0014003805d04360864036806f010a017c08d80650266008c2f28245010204e41d08cff0596024c0da405f80fe07d4036829500be0ac40d282ad015e06d2042c005000e07d410d82190096042c084811b00ca0a0406d824301021b347688085059606d2042c085020502060db81a501d6073a03ac1f5009601fc002800700ba086c036807504fe042401e80450102034404e85fd017d0276144827f0212011403f803d070209f404d809f016a027205fc1f5043601b43028157016b090c07f4081808a0e040fa804b20ee020203ac005009601fc00381f50436028c0b8406f800a18142fe8075036a0b9c1228c910bd6323a035c1f5009601fc0028007065e02d402e821b014601ac0378150816b02d410d805c816b0cbc0fa804b00fe0014003806d0146017410c825f00ca0c8c03782af01920422051c079031501fe2b385610bc9012e051804b002e01fc08b40a3800a012c0cb801701ba045c2b38269008a0e1483b80b50a2a1c0204fc04520ee02d4243409d892612540db409b80420e14084407f800a040403f4083800a042a03fc10b0042011402a407d83f20a0c3034063850607e2025c0ad009601fc0028567009b0e04022826880970404002c083000a07940254033806617d42f68ca48097020c00281b500ee30aa00fc175010e08640514015897e13f418e868300f9001600280168023197c06c40058022020c2b7804b000a09742c48891080a101c00f8dd3015a06d430b851702e202c400a817d00c6315a00ac1f3002a013200fc5890ade3d9c8158c3c800b020c05681b50c2e004410080dd0c5200140c94011810602b40da877b009615bc79883810136005c28a861700221ca4153801f0fa202f2008c0830ef63cc400b85150ade012c1c0809b001207cc2d98f61034e033c8ae80108103038407c80d102fe04bc0408022812b0814644401581820052046c07902e1020e088801280fb180425440018002033203dc00102c501de000809e80e700040ed407180021682035c00100e501a60008d0c80cf00044e5406180020182020c00113a500ce64d85eb193d007614380da8037099426b825c80233d5c0d381790039002600484db04b900360a984be800b00cc000c005001a18a400082571885001600b800d0036010400891c9107617fc0024011802e0044033858909ae01a43728c3c80d301a481c8066800b0d2c002406980ce005c0088517001a006c05880411c5e135c01c823b20563f2c7b38137207e06640464067802e067c0084041802e00440568177008204d44438128808302b40bb86510a26005c00884d70906145c1f2858909a201042a8872f20a61b941bc856d187e182464b8c6d0b7a39741af81eb06e218cc3178720808300340bb8017002202b426b8517207240ac7e5853f1ece20ec0a08137207e03cc5cf401b802e00340734011802e004428a84d7001a0004056825b023e17040d89105187e1e9c380915d0db22162008c011015a000406a8e190e9e1e8c8828188802300040d8800d8036005c0cf8013002201ac020800d002e006c04d811100ce026c132818702221bcc041802302360a9466a8020802301ac00d8071008201f400b8001040e083c04e8011044a0174221854302220504034800705de0b942ff80be80d701c400080df00820c14047401b812a044400b806b00e20104000807702be058412080070036205c85886210c4605c405f807900b6043a00dc01700d6010403b85cd02c202540888101003501de03b806b002e4724849862109ae14540f18095007201ea04ac041011f0a6c02e407b82220c1400382e500da41e410d8fcb011e05e41c0815b057101ae035807b00ba163c11d8c3c80f701040568095028203540888077060a423c03d409581aa18542c484610a2606cc905815d0e961d443aa84af09562d7467686db03ae359c3b0407b815a18540b480c5130e045203bc27300e30104000807b012a0cfc313806b036601040c280170a2a135c03d809500e20f9403b832700ba1b540888def0282078c8498107008a0e0204ac07b012a01040ec806a812b) (ReplayFast.packedGroup 6 0x2b401e850f0212031400380030b760034009845b002a002c39883f3029a0da41ea83d7043a099c21c804904260604038400b807a116c28787650536002c00c4015807a116c00a87310f02420200ac03d08b627741f9862706d242c403b8c3a802700e400180ad001a004c01e850f003a0874229810901ae009c06880fd002a00f42298027021203142dd89dd029a189c1ea81d30872056425984a0803b114c1eb89410f260532009c0ad007a143c0038003001a004c10e805f07ae00240a680158e621d9400c4013802a099c0e190e9003d001e02a80130286001a00cc0710a4a42c40ff401380aa16bc0098050802b070c0a7401384960422001c0030026017400a855d049601b200ac00d18ae0064001801d0212003400a828717da044c5e9401d80260174001824901790066001800d194e000403585a9002b17ac655401384420144006858b194d000e00b8143001a00640018013002a31bc6538c990bea00dc65081271751006600e8741015a003400c8453004203142dd84531eea143c099804b2162189c14e82770246019c4a083d719ce173c3358041052a19440444021801a328200cc015015a143c00e87410f1e050c09980c50b7600341788007008a159c85880210876045c045829d0c4e08741eb866b0c96194400c82091c9612ac39e402185e20734024802123ae0172010c2210132090c22d8c7d18ea31fc5f78215195900560a18014803b358c2dd817a802b001c02a40138286003e2b38024801b0bc4304800f0b0e02b4320878f003a092c03780c50026003402682a500a9004e001845b0b820982006c00f003a092c037855f01ae004c815800d12423d9c40b8016802700540098628802b003c00e824b00de035c01080b7049e00e430482f10b0e02b4320878f1ac60b8416b80170abe182408b82650052188402d80731aee12ec0ba8023002a04fa014c0f700ad0076007823b1d02023c009c2a7002d003e0088013009a02e4025801d001e181a00ec277002d003e8af8f670c521784007801c80270b7c0098565004b001c0224013804a004416f80210026049c03e4013802e0b7c009801105e202b401285e500420b8430480290076162440b864100b61e3c6b18d77022900a604c8062804b009416f806e804b004402686291ece457c03780050172005c30382772126003c2f0401da126005a001c29d0079000600e8555046a000c00085eb026617d45e88bcf00962f340fd86e919f6014c1418bca800302a400040038bd61b8c012812517be1b8c0128125003a08d42aa8133176a00bc00080030506085c5f44025803a08d4099826f0b0e016200ec5f5187617ac1378c150b5e01ec1378c13050604cc137801d181a00a45dc401d84de00740928bd6803b17ac1378025003a012c03f818c803b17ac13785f5003900962f5826f0bea009400ec01d18e500962f5813304de161c025808101060a0c7e08025170a2e5c5bd8b91005300c434c8068804b161c015802917662f8c0128be48053013c35686af19f61acc0348028810717ac6388b9b17ce2f24018823d009e46fc034408184de07e41468c1480b3017402c825480ff161c031401b84ce006a03dc567008901e62e08034801b00341c04077801a06fa03ac00d20f501ce006827a80df0034136406d801a09a2035c00d03bd019600681ca80bf0034039402d801a00b202dc00d07d901560068cd480a300348b8404d801a4572024c00d02dd011e0069062808b00342e3403f801a2c5201ec00d031100ee0068045047e0e042b591c8806b00340b54027801a1f8a00ec1330039007e00b801b84ca08c200cc18302ed00560538176801b0034008c29d00c100360068279002d003606c800d006600440f480bb000a098a008c00d002e0a7c00a809900210056019844702e2177c021401180ba162c03d8094801b005c0088517001a093411d82aa801b0044002800d053e02b42dd8587002a04440da80770c2e47aa00ac597047615e4132821080230a7c06c8027001a05142ae810902360044105808d053e00542e68e81124240ac04c4015836e059c01d81b5002a016c06340158a3e06da008c0d90212003401381450aba02ec0328263001203a40238170801b0364041841a8013012c002800b001a002401f806b0e3d0026006800b001200141198221000a1c7c50d80150b0a004401a8172802b18dc0b84011809601fc2c281730702224400b400980960034005822100fe001400380110e3e195c00a82050012066c25f80a10382430c1c080fd2059005603f8253040a0674405806d004e32740f8816e8023012c00685e50016088400884b90e9241fc35480da8023012c005807f0442005c00d886e801b002c110804b00fe08ec846800b000a06ac111400b809601fc002800700be00341488929052e052408d805d0102161c008825105e205c403c80a3008e005c29f8579037613dc05880a5015a013400c810b0b76007c005804906f60054048401f84ba006c47080c70c1247aa00cc04501b2006c0864015800a011413681ed124240aa008c03f20ae417c127819500de004407880ab0369004624c854b1ece01d4172400d801a017c025800500ba004400c8015007a0364142865e802b004400c80450096005414980f9016641da00ac11b00ca41dc0284011809601fc0028007007e)) (q (ReplayFast.packedGroup 3 0x11c25084b3030201dc03a80fd0871001e0008569008e001c01940018002173c0048003015a003400b861521620752000c007000616ec056800d001604cc0368567002a00440008013001e007400d845d005a42c430a803e803b114c00dc1cd0132006614c805c802700f40098c9a802b02b40058011087616ec000800f8bee00d43c08d63219e0462005c00b015a185c001400b821206d40058019001e005461d829d024e001c1384015801e06d4005829d000e0a2c00a4019836a002c003800f087600542298034802b0a7404b81cc8027114c22b805f003607fa005c00b008e159c001800d015a01c485880168017) (ReplayFast.packedGroup 2 0xad00c21c6401a8061002e0a7400180010256129c021400180c200041a78354800703ec00184f904ee3464071400384ee03ec0f080e2800300040568079187d00060028001000602b430b81b502220062002c003015a01c4003800100ca16b40028569000602b4006800905ba185c0da4009a162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26878 : (runProg 6 (evenMask 217) (s26878,get4 s26878 0) p26878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h78 h80 h87 h88 h91 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u24 := (R (R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88) u94 94)
  have good : Claims4 f s26878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4190,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R Z5245 u126 126),Z920,Z920⟩,⟨Z1976,Z7246,Z1976,Z1976⟩,(R u113 Z2930 113)⟩,⟨⟨Z174,Z4628,Z174,Z174⟩,⟨(R u87 Z1186 87),(R Z5410 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2101 u120 120),(R (R Z7688 u30 30) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u128 Z3246 128)⟩,⟨⟨Z341,(R (R Z4940 u27 27) u91 91),Z341,Z341⟩,⟨Z1450,(R (R Z5667 u27 27) u91 91),Z1450,Z1450⟩,(R u45 Z2330 45),Z3559⟩,⟨⟨(R u107 Z556 107),(R (R Z5086 u78 78) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1780,Z6726,Z1780,Z1780⟩,(R u113 Z2616 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4364 u22 22) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5270,Z989,Z989⟩,⟨Z1995,(R (R Z7322 u16 16) u80 80),Z1995,Z1995⟩,Z2982⟩,⟨⟨Z190,Z4740,Z190,Z190⟩,⟨Z1254,(R (R Z5462 u22 22) u126 126),Z1254,Z1254⟩,⟨(R Z2205 u105 105),(R (R Z7785 u30 30) u94 94),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3326⟩,⟨⟨Z380,Z4984,Z380,Z380⟩,⟨Z1510,(R (R (R Z5691 u27 27) u91 91) u126 126),Z1510,Z1510⟩,(R (R Z2457 u16 16) u47 47),Z3632⟩,⟨⟨Z607,(R (R (R Z5128 u27 27) u78 78) u91 91),Z607,Z607⟩,⟨Z1849,Z6843,Z1849,Z1849⟩,(R u49 Z2688 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4471 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z5346,Z1019,Z1019⟩,⟨(R u56 Z2052 56),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z237 65),(R Z4812 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z5601,Z1311,Z1311⟩,Z2242,Z3417⟩,⟨⟨Z459,Z5006,Z459,Z459⟩,⟨Z1602,(R Z5736 u126 126),Z1602,Z1602⟩,(R u113 Z2513 113),Z3682⟩,⟨⟨(R u109 Z660 109),(R Z5165 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1878,(R (R Z6929 u16 16) u80 80),Z1878,Z1878⟩,(R u56 Z2748 56),(R (R Z4002 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4506 u27 27) u91 91) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1071 87),Z5368,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u56 Z2068 56),(R (R Z7402 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3163⟩,⟨⟨(R Z298 u78 78),Z4869,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1349,Z5638,Z1349,Z1349⟩,(R u107 Z2277 107),Z3463⟩,⟨⟨Z505,Z5046,Z505,Z505⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5796,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2551 113),Z3756⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5202,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u109 Z1931 109),(R (R Z7066 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2834 u120 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4226,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R (R Z5249 u27 27) u91 91),Z924,Z924⟩,⟨Z1983,(R (R Z7263 u30 30) u94 94),Z1983,Z1983⟩,Z2946⟩,⟨⟨Z178,Z4656,Z178,Z178⟩,⟨(R u87 Z1191 87),(R Z5435 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2177 u41 41),(R (R Z7736 u30 30) u94 94),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u87 Z345 87),(R Z4950 u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5673 u27 27) u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u45 Z2334 45),Z3591⟩,⟨⟨Z579,(R (R Z5095 u22 22) u78 78),Z579,Z579⟩,⟨(R u43 Z1789 43),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 (R u56 Z2645 56) 60),Z3831⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4423 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z994 24),Z5280,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z2021 u47 47),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4753 u22 22) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1286,(R (R Z5508 u22 22) u126 126),Z1286,Z1286⟩,⟨(R u43 Z2214 43),(R (R Z7791 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3337⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4990,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1516 u94 94),(R (R Z5697 u27 27) u91 91),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u128 Z2475 128),Z3653⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1858,(R (R Z6854 u30 30) u94 94),Z1858,Z1858⟩,(R u113 Z2708 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4478 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,(R (R Z5352 u27 27) u91 91),Z1029,Z1029⟩,⟨Z2056,(R (R Z7379 u16 16) u80 80),Z2056,Z2056⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z258,Z4830,Z258,Z258⟩,⟨Z1321,Z5608,Z1321,Z1321⟩,(R u43 Z2246 43),Z3434⟩,⟨⟨Z471,Z5012,Z471,Z471⟩,⟨(R u87 Z1612 87),(R Z5752 u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2517 113),Z3688⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5171 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1884,Z6943,Z1884,Z1884⟩,(R (R Z2782 u120 120) u126 126),Z4016⟩⟩,⟨⟨⟨Z141,(R (R Z4511 u27 27) u91 91),Z141,Z141⟩,⟨(R u87 Z1083 87),Z5382,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2079,Z7448,Z2079,Z2079⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z315,(R Z4913 u78 78),Z315,Z315⟩,⟨(R Z1356 u94 94),(R (R Z5653 u27 27) u91 91),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2309 45),Z3488⟩,⟨⟨(R Z510 u78 78),(R (R Z5058 u22 22) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1731,(R Z5816 u126 126),Z1731,Z1731⟩,(R u113 Z2555 113),Z3761⟩,⟨⟨(R Z776 u111 111),(R Z5209 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1955,(R (R Z7086 u30 30) u94 94),Z1955,Z1955⟩,(R u56 Z2846 56),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4284,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R (R Z5253 u27 27) u91 91),Z933,Z933⟩,⟨Z1987,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z1987,Z1987⟩,Z2953⟩,⟨⟨Z182,Z4692,Z182,Z182⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5444 u22 22) u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2197,(R (R Z7773 u30 30) u94 94),Z2197,Z2197⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z354,(R Z4958 u22 22),Z354,Z354⟩,⟨Z1466,(R (R Z5679 u27 27) u91 91),Z1466,Z1466⟩,(R u45 Z2338 45),Z3608⟩,⟨⟨Z589,(R (R (R Z5115 u27 27) u78 78) u91 91),Z589,Z589⟩,⟨(R u107 Z1815 107),Z6779,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2664,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4442,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1000 24),(R Z5301 u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z2043 u111 111),(R (R Z7357 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u1 Z207 1),(R (R Z4766 u78 78) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1301 u91 91),(R (R Z5590 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3372⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4994 u27 27) u91 91),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1575,Z5708,Z1575,Z1575⟩,(R u49 Z2505 49),Z3665⟩,⟨⟨Z618,(R (R Z5146 u78 78) u126 126),Z618,Z618⟩,⟨Z1863,(R (R Z6885 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2718 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4488 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R (R Z5356 u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2060,(R (R Z7386 u16 16) u80 80),Z2060,Z2060⟩,(R u45 Z3115 45)⟩,⟨⟨Z276,(R (R Z4840 u27 27) u91 91),Z276,Z276⟩,⟨(R Z1333 u30 30),(R Z5615 u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u60 (R u43 Z2250 43) 60),Z3451⟩,⟨⟨Z478,Z5016,Z478,Z478⟩,⟨(R Z1621 u91 91),Z5762,(R Z1621 u91 91),(R Z1621 u91 91)⟩,Z2522,Z3712⟩,⟨⟨(R Z696 u30 30),(R (R Z5181 u78 78) u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1888,(R (R Z7006 u30 30) u94 94),Z1888,Z1888⟩,(R u56 Z2793 56),(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z159,Z4536,Z159,Z159⟩,⟨Z1131,Z5391,Z1131,Z1131⟩,⟨Z2086,Z7471,Z2086,Z2086⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z330,Z4921,Z330,Z330⟩,⟨Z1413,(R (R Z5657 u27 27) u91 91),Z1413,Z1413⟩,(R u109 Z2315 109),Z3496⟩,⟨⟨(R u43 Z519 43),(R Z5067 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1756,(R Z5855 u126 126),Z1756,Z1756⟩,(R u49 Z2576 49),Z3765⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5215 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1965,(R (R Z7173 u16 16) u80 80),Z1965,Z1965⟩,(R u56 (R u24 Z2853 24) 56),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4321 u22 22) u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z968 87),Z5262,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1991,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z1991,Z1991⟩,(R u60 Z2962 60)⟩,⟨⟨Z186,Z4734,Z186,Z186⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2201,(R (R Z7780 u30 30) u94 94),Z2201,Z2201⟩,Z3322⟩,⟨⟨(R u24 Z365 24),(R (R Z4979 u27 27) u91 91),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1490 u30 30),(R (R (R Z5685 u27 27) u91 91) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2360 109),Z3615⟩,⟨⟨Z594,(R Z5120 u78 78),Z594,Z594⟩,⟨Z1833,Z6788,Z1833,Z1833⟩,(R Z2677 u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4462 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1006 24),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z2048 u111 111),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z4787 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1306 u91 91),(R (R (R Z5596 u27 27) u91 91) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u107 Z2238 107),Z3392⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5000 u27 27) u91 91) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5723 u126 126),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u113 Z2509 113),Z3674⟩,⟨⟨(R u45 Z628 45),(R (R Z5155 u78 78) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1873,(R (R Z6917 u16 16) u80 80),Z1873,Z1873⟩,(R u113 Z2726 113),(R (R Z3926 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4492 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u88 88),(R (R Z5362 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2064,(R (R Z7392 u16 16) u80 80),Z2064,Z2064⟩,(R u109 Z3147 109)⟩,⟨⟨Z289,(R (R Z4844 u27 27) u91 91),Z289,Z289⟩,⟨Z1342,Z5625,Z1342,Z1342⟩,(R u107 Z2270 107),Z3456⟩,⟨⟨Z495,(R Z5034 u126 126),Z495,Z495⟩,⟨(R u128 Z1658 128),Z5769,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u49 Z2530 49),Z3719⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5196 u27 27) u91 91),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u45 Z1905 45),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u87 Z2828 87),Z4071⟩⟩,⟨⟨⟨Z166,Z4592,Z166,Z166⟩,⟨(R Z1144 u88 88),Z5397,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2096 u120 120),Z7526,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u87 Z334 87),Z4928,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u60 Z1429 60),(R (R Z5663 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2326 109),Z3521⟩,⟨⟨(R u107 Z542 107),(R Z5077 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1774,(R (R Z6715 u16 16) u80 80),Z1774,Z1774⟩,(R u113 Z2604 113),Z3773⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5238,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1970,(R (R Z7185 u16 16) u80 80),Z1970,Z1970⟩,(R u49 Z2902 49),(R Z4166 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4206 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,Z5246,Z921,Z921⟩,⟨Z1979,(R (R Z7248 u30 30) u94 94),Z1979,Z1979⟩,(R u113 Z2934 113)⟩,⟨⟨Z175,Z4632,Z175,Z175⟩,⟨(R u87 Z1187 87),(R Z5417 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2155,(R (R Z7697 u30 30) u94 94),Z2155,Z2155⟩,Z3250⟩,⟨⟨(R u87 Z342 87),Z4941,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1451,(R (R (R Z5670 u27 27) u91 91) u126 126),Z1451,Z1451⟩,(R u45 Z2331 45),Z3560⟩,⟨⟨(R Z559 u91 91),(R Z5087 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1781,(R (R Z6732 u16 16) u80 80),Z1781,Z1781⟩,(R u113 Z2617 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4366 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z990 24),Z5271,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z2017 u47 47),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2992⟩,⟨⟨Z191,(R Z4749 u126 126),Z191,Z191⟩,⟨(R Z1275 u27 27),(R Z5487 u22 22),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R Z2206 u105 105),(R (R Z7787 u30 30) u94 94),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3327⟩,⟨⟨Z383,Z4985,Z383,Z383⟩,⟨(R Z1513 u94 94),(R (R Z5692 u27 27) u91 91),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3635⟩,⟨⟨Z611,(R (R (R Z5129 u27 27) u78 78) u91 91),Z611,Z611⟩,⟨Z1850,(R (R Z6849 u30 30) u94 94),Z1850,Z1850⟩,(R u49 Z2694 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4472 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5347,Z1023,Z1023⟩,⟨Z2053,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z2053,Z2053⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z4826 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,Z5603,Z1315,Z1315⟩,(R u43 Z2243 43),Z3418⟩,⟨⟨Z460,Z5007,Z460,Z460⟩,⟨(R u87 Z1606 87),Z5738,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2514 113),Z3683⟩,⟨⟨(R u109 Z663 109),(R Z5166 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1879,Z6932,Z1879,Z1879⟩,Z2770,(R (R Z4003 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4507 u27 27) u91 91) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1072 87),(R Z5371 u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u56 Z2069 56),Z7406,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z299 u78 78),Z4876,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1353,Z5642,Z1353,Z1353⟩,(R u45 Z2299 45),Z3464⟩,⟨⟨(R Z506 u78 78),(R Z5049 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5800 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2552 113),Z3758⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5203,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1939,Z7068,Z1939,Z1939⟩,(R u56 Z2841 56),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4262,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5250 u27 27) u91 91),Z926,Z926⟩,⟨Z1984,Z7270,Z1984,Z1984⟩,(R u60 Z2947 60)⟩,⟨⟨Z179,Z4674,Z179,Z179⟩,⟨(R u87 Z1192 87),(R Z5436 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2178 u41 41),(R (R Z7739 u30 30) u94 94),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u87 Z346 87),Z4951,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5674 u27 27) u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u45 Z2335 45),Z3595⟩,⟨⟨(R Z586 u16 16),(R (R Z5096 u22 22) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z6773 u16 16) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u60 (R u56 Z2646 56) 60),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4424 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z995 24),Z5287,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2032,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),Z2032,Z2032⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u1 Z200 1),(R Z4755 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R (R Z5587 u27 27) u91 91),Z1287,Z1287⟩,⟨(R u43 Z2222 43),(R (R Z7794 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3339⟩,⟨⟨(R Z402 u88 88),(R (R Z4991 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1517 u94 94),(R (R (R Z5700 u27 27) u91 91) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u128 Z2478 128),Z3654⟩,⟨⟨Z615,(R (R (R Z5133 u27 27) u78 78) u91 91),Z615,Z615⟩,⟨Z1859,Z6874,Z1859,Z1859⟩,(R u113 Z2712 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4480 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R (R Z5353 u27 27) u91 91),Z1030,Z1030⟩,⟨(R u56 Z2057 56),(R (R Z7381 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3105⟩,⟨⟨Z262,Z4837,Z262,Z262⟩,⟨Z1322,Z5609,Z1322,Z1322⟩,(R u43 Z2247 43),Z3436⟩,⟨⟨Z472,Z5013,Z472,Z472⟩,⟨(R u87 Z1613 87),Z5753,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2518 113),Z3707⟩,⟨⟨(R Z693 u16 16),(R Z5172 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1885,(R (R Z6950 u30 30) u94 94),Z1885,Z1885⟩,(R (R Z2784 u120 120) u126 126),Z4020⟩⟩,⟨⟨⟨Z149,(R (R Z4512 u27 27) u91 91),Z149,Z149⟩,⟨Z1093,Z5384,Z1093,Z1093⟩,⟨Z2080,(R (R Z7453 u30 30) u94 94),Z2080,Z2080⟩,(R Z3183 u30 30)⟩,⟨⟨Z318,(R Z4914 u78 78),Z318,Z318⟩,⟨Z1357,(R (R Z5654 u27 27) u91 91),Z1357,Z1357⟩,(R u45 Z2310 45),Z3489⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1742,(R Z5830 u126 126),Z1742,Z1742⟩,(R u113 Z2556 113),Z3762⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1956,(R (R Z7139 u30 30) u94 94),Z1956,Z1956⟩,(R u56 (R u24 Z2847 24) 56),(R Z4126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R (R Z5256 u27 27) u91 91) u126 126),Z934,Z934⟩,⟨Z1988,(R (R Z7300 u16 16) u80 80),Z1988,Z1988⟩,(R u60 Z2957 60)⟩,⟨⟨Z183,(R Z4704 u126 126),Z183,Z183⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5445 u22 22) u27 27) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2198,(R (R Z7774 u30 30) u94 94),Z2198,Z2198⟩,Z3317⟩,⟨⟨(R u24 Z356 24),(R Z4959 u22 22),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1477,(R (R Z5680 u27 27) u91 91),Z1477,Z1477⟩,(R u45 Z2339 45),Z3609⟩,⟨⟨(R Z590 u16 16),(R Z5117 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1818 107),Z6783,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2670,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4448,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),Z5302,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z2044 u111 111),(R (R Z7359 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u65 Z221 65),Z4771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1302 u91 91),(R (R Z5591 u27 27) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u107 Z2228 107),Z3373⟩,⟨⟨(R u1 Z414 1),(R (R Z4995 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1576,Z5709,Z1576,Z1576⟩,(R u113 Z2506 113),Z3668⟩,⟨⟨(R u45 Z622 45),(R Z5149 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1864,Z6886,Z1864,Z1864⟩,(R u113 Z2719 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4489 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u88 88),(R (R Z5357 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u56 Z2061 56),(R (R Z7388 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u45 Z3121 45)⟩,⟨⟨Z277,(R (R Z4841 u27 27) u91 91),Z277,Z277⟩,⟨Z1335,Z5617,Z1335,Z1335⟩,(R u43 Z2251 43),Z3452⟩,⟨⟨Z483,(R Z5019 u126 126),Z483,Z483⟩,⟨Z1625,Z5763,Z1625,Z1625⟩,(R u49 Z2525 49),Z3713⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5182 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1889,(R (R Z7007 u30 30) u94 94),Z1889,Z1889⟩,(R u56 Z2795 56),(R Z4061 u22 22)⟩⟩,⟨⟨⟨Z160,Z4568,Z160,Z160⟩,⟨Z1140,Z5392,Z1140,Z1140⟩,⟨Z2088,Z7476,Z2088,Z2088⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z331,Z4924,Z331,Z331⟩,⟨Z1425,(R (R Z5658 u27 27) u91 91),Z1425,Z1425⟩,(R u109 Z2316 109),Z3498⟩,⟨⟨(R u43 Z521 43),(R (R Z5071 u78 78) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1768,Z5856,Z1768,Z1768⟩,(R u49 Z2579 49),Z3767⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5221 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1966,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),Z1966,Z1966⟩,(R u56 (R u24 Z2856 24) 56),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z969 87),Z5263,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1992,(R (R Z7314 u16 16) u80 80),Z1992,Z1992⟩,Z2963⟩,⟨⟨Z187,(R Z4736 u22 22),Z187,Z187⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2202 u105 105),(R (R Z7782 u30 30) u94 94),(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z3323⟩,⟨⟨(R u24 Z369 24),Z4981,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1491 u30 30),(R (R Z5686 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R (R Z2381 u78 78) u126 126),Z3616⟩,⟨⟨Z599,(R (R Z5125 u78 78) u126 126),Z599,Z599⟩,⟨Z1837,Z6790,Z1837,Z1837⟩,(R (R Z2679 u120 120) u124 124),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4464 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1007 24),(R (R Z5340 u27 27) u91 91),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2049,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z2049,Z2049⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R (R Z5597 u27 27) u91 91),Z1307,Z1307⟩,(R u107 Z2239 107),Z3399⟩,⟨⟨(R u65 Z440 65),(R (R Z5001 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5724,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,(R u113 Z2510 113),Z3675⟩,⟨⟨(R u45 Z634 45),(R Z5159 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1874,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z1874,Z1874⟩,Z2734,Z3976⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4494 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z5363,Z1042,Z1042⟩,⟨(R u56 Z2065 56),(R (R Z7393 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3150 109)⟩,⟨⟨Z292,(R (R (R Z4847 u27 27) u91 91) u126 126),Z292,Z292⟩,⟨Z1343,(R Z5630 u126 126),Z1343,Z1343⟩,(R u107 Z2272 107),Z3458⟩,⟨⟨Z499,(R Z5040 u126 126),Z499,Z499⟩,⟨(R (R (R Z1672 u80 80) u88 88) u94 94),(R Z5777 u126 126),(R (R (R Z1672 u80 80) u88 88) u94 94),(R (R (R Z1672 u80 80) u88 88) u94 94)⟩,(R u49 Z2532 49),Z3733⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5197,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1913,(R (R Z7062 u16 16) u80 80),Z1913,Z1913⟩,Z2830,(R (R Z4074 u27 27) u91 91)⟩⟩,⟨⟨⟨Z167,Z4600,Z167,Z167⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5401 u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2098 u120 120),(R (R Z7537 u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u128 Z3241 128)⟩,⟨⟨Z335,Z4929,Z335,Z335⟩,⟨(R u60 Z1431 60),(R (R Z5664 u27 27) u91 91),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2327 109),Z3524⟩,⟨⟨(R u107 Z545 107),(R Z5079 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1775,Z6716,Z1775,Z1775⟩,(R u113 Z2605 113),Z3774⟩,⟨⟨(R Z906 u22 22),Z5239,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1972,(R (R Z7193 u30 30) u94 94),Z1972,Z1972⟩,(R u113 Z2921 113),(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4208 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5247 u27 27) u91 91),Z922,Z922⟩,⟨Z1981,Z7255,Z1981,Z1981⟩,(R u113 Z2937 113)⟩,⟨⟨Z176,(R Z4644 u126 126),Z176,Z176⟩,⟨(R u87 Z1188 87),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2175,(R (R Z7703 u30 30) u94 94),Z2175,Z2175⟩,(R Z3263 u111 111)⟩,⟨⟨(R u87 Z343 87),Z4943,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1453,(R (R Z5671 u27 27) u91 91),Z1453,Z1453⟩,(R u45 Z2332 45),Z3570⟩,⟨⟨Z565,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z565,Z565⟩,⟨Z1782,Z6733,Z1782,Z1782⟩,Z2626,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4421 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R Z5275 u126 126),Z992,Z992⟩,⟨(R Z2018 u47 47),(R (R Z7327 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z192,Z4750,Z192,Z192⟩,⟨(R Z1276 u27 27),(R (R Z5492 u22 22) u126 126),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2212 43),(R (R Z7788 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3328⟩,⟨⟨Z386,Z4986,Z386,Z386⟩,⟨(R Z1514 u94 94),(R (R Z5693 u27 27) u91 91),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3641⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1853,(R (R Z6850 u30 30) u94 94),Z1853,Z1853⟩,(R u49 Z2699 49),Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4474 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R Z5350 u126 126),Z1024,Z1024⟩,⟨Z2054,(R (R Z7377 u16 16) u80 80),Z2054,Z2054⟩,(R u60 Z3076 60)⟩,⟨⟨Z247,Z4827,Z247,Z247⟩,⟨Z1316,(R Z5606 u126 126),Z1316,Z1316⟩,(R u43 Z2244 43),Z3432⟩,⟨⟨Z466,(R Z5010 u126 126),Z466,Z466⟩,⟨(R u87 Z1607 87),Z5742,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2515 113),Z3684⟩,⟨⟨(R u109 Z664 109),(R Z5167 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1882,Z6939,Z1882,Z1882⟩,Z2779,(R (R Z4004 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4508 u27 27) u91 91) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,Z5372,Z1076,Z1076⟩,⟨Z2076,(R (R Z7435 u30 30) u94 94),Z2076,Z2076⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z300,(R (R (R Z4909 u27 27) u78 78) u91 91),Z300,Z300⟩,⟨(R Z1354 u94 94),(R Z5645 u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2300 45),Z3465⟩,⟨⟨(R Z507 u78 78),(R Z5056 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5805 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2553 113),Z3759⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5206 u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1943,Z7075,Z1943,Z1943⟩,(R u56 Z2843 56),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4266 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R (R Z5251 u27 27) u91 91),Z927,Z927⟩,⟨Z1985,(R (R Z7293 u16 16) u80 80),Z1985,Z1985⟩,(R u60 Z2949 60)⟩,⟨⟨Z180,Z4676,Z180,Z180⟩,⟨(R u87 Z1193 87),(R Z5442 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2195,Z7759,Z2195,Z2195⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z348,(R (R (R Z4954 u22 22) u27 27) u91 91),Z348,Z348⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z5675 u27 27) u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u45 Z2336 45),Z3596⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5100 u22 22) u78 78) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1802 43),(R (R Z6774 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u56 Z2647 56),Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4438,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z996 24),(R Z5290 u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2038,(R (R Z7354 u16 16) u80 80),Z2038,Z2038⟩,Z2999⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1290,(R (R Z5588 u27 27) u91 91),Z1290,Z1290⟩,⟨(R u43 Z2223 43),Z7821,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3351⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4992 u27 27) u91 91),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1518,(R (R Z5701 u27 27) u91 91),Z1518,Z1518⟩,(R (R Z2483 u80 80) u111 111),Z3656⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z5136 u27 27) u78 78) u91 91) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1861,Z6879,Z1861,Z1861⟩,(R u113 Z2713 113),Z3881⟩⟩,⟨⟨⟨Z87,(R (R Z4484 u27 27) u91 91),Z87,Z87⟩,⟨Z1031,(R (R Z5354 u27 27) u91 91),Z1031,Z1031⟩,⟨Z2058,(R (R Z7383 u16 16) u80 80),Z2058,Z2058⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z268 u22 22),(R (R Z4838 u27 27) u91 91),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1323,Z5610,Z1323,Z1323⟩,(R u60 (R u43 Z2248 43) 60),Z3437⟩,⟨⟨Z475,Z5014,Z475,Z475⟩,⟨Z1614,Z5754,Z1614,Z1614⟩,(R u113 Z2519 113),Z3708⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5173 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1886,(R (R Z7002 u30 30) u94 94),Z1886,Z1886⟩,(R (R Z2786 u120 120) u126 126),(R Z4042 u126 126)⟩⟩,⟨⟨⟨Z152,Z4514,Z152,Z152⟩,⟨Z1127,(R Z5388 u126 126),Z1127,Z1127⟩,⟨Z2082,(R (R Z7456 u30 30) u94 94),Z2082,Z2082⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z328,(R (R Z4919 u78 78) u126 126),Z328,Z328⟩,⟨(R Z1358 u94 94),(R (R Z5655 u27 27) u91 91),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2311 45),Z3491⟩,⟨⟨Z512,(R Z5065 u78 78),Z512,Z512⟩,⟨Z1754,(R Z5837 u126 126),Z1754,Z1754⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5213 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,(R (R Z7143 u30 30) u94 94),Z1962,Z1962⟩,(R u56 (R u24 Z2850 24) 56),(R (R Z4130 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4294,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u23 23),(R (R Z5257 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1989,(R (R Z7304 u16 16) u80 80),Z1989,Z1989⟩,(R u60 Z2958 60)⟩,⟨⟨Z184,Z4708,Z184,Z184⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5446 u22 22) u27 27) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2199,(R (R Z7776 u30 30) u94 94),Z2199,Z2199⟩,Z3319⟩,⟨⟨(R u24 Z359 24),(R Z4960 u22 22),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1479,(R (R Z5681 u27 27) u91 91),Z1479,Z1479⟩,(R u109 Z2356 109),Z3613⟩,⟨⟨(R Z591 u16 16),(R Z5118 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z6784 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2675 u120 120) u124 124),Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4450,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1002 24),(R Z5305 u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2046 u111 111),(R (R Z7360 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z225 65),(R (R Z4772 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1304 u91 91),(R (R Z5592 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u107 Z2229 107),Z3375⟩,⟨⟨(R Z429 u41 41),(R (R Z4996 u27 27) u91 91),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1582,Z5710,Z1582,Z1582⟩,(R u113 Z2507 113),Z3671⟩,⟨⟨(R u45 Z625 45),(R Z5150 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1867,(R (R Z6892 u30 30) u94 94),Z1867,Z1867⟩,(R u113 Z2720 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4490 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R (R Z5358 u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2062,(R (R Z7389 u16 16) u80 80),Z2062,Z2062⟩,(R u109 Z3143 109)⟩,⟨⟨Z283,(R (R Z4842 u27 27) u91 91),Z283,Z283⟩,⟨Z1336,(R Z5623 u126 126),Z1336,Z1336⟩,(R u60 (R u43 Z2252 43) 60),Z3454⟩,⟨⟨Z488,Z5023,Z488,Z488⟩,⟨(R u24 Z1630 24),(R Z5766 u126 126),(R u24 Z1630 24),(R u24 Z1630 24)⟩,(R u49 Z2526 49),Z3715⟩,⟨⟨Z724,(R (R Z5192 u78 78) u126 126),Z724,Z724⟩,⟨Z1890,Z7023,Z1890,Z1890⟩,Z2801,(R Z4064 u22 22)⟩⟩,⟨⟨⟨Z161,Z4572,Z161,Z161⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5395 u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2090,Z7477,Z2090,Z2090⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u87 Z332 87),(R (R Z4925 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u60 Z1426 60),(R (R (R Z5661 u27 27) u91 91) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2317 109),Z3501⟩,⟨⟨(R u43 Z525 43),(R Z5075 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1770,(R Z5862 u126 126),Z1770,Z1770⟩,(R u113 Z2602 113),Z3769⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5235 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1967,(R (R Z7183 u16 16) u80 80),Z1967,Z1967⟩,(R u56 (R u24 Z2859 24) 56),(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4340 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z981 87),Z5267,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1993,(R (R Z7317 u16 16) u80 80),Z1993,Z1993⟩,Z2964⟩,⟨⟨Z188,Z4738,Z188,Z188⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R (R (R Z5452 u22 22) u27 27) u91 91) u126 126),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2203 u105 105),(R (R Z7783 u30 30) u94 94),(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z3324⟩,⟨⟨(R u24 Z372 24),Z4982,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1506,(R (R Z5687 u27 27) u91 91),Z1506,Z1506⟩,Z2435,Z3618⟩,⟨⟨Z605,(R Z5126 u78 78),Z605,Z605⟩,⟨Z1841,(R (R Z6797 u30 30) u94 94),Z1841,Z1841⟩,(R (R Z2680 u120 120) u124 124),Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4469 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1008 24),Z5343,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2050,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z2050,Z2050⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z232 65),(R Z4806 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,Z5598,Z1309,Z1309⟩,(R u107 Z2240 107),Z3403⟩,⟨⟨(R u65 Z446 65),Z5003,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1600 87),(R Z5730 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨(R u109 Z657 109),(R (R Z5163 u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1875,(R (R Z6926 u16 16) u80 80),Z1875,Z1875⟩,(R u56 Z2736 56),Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4496 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5364,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u56 Z2066 56),(R (R Z7395 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z295 u78 78),(R (R Z4848 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1347,Z5631,Z1347,Z1347⟩,(R u107 Z2273 107),Z3460⟩,⟨⟨Z500,Z5042,Z500,Z500⟩,⟨Z1678,Z5789,Z1678,Z1678⟩,(R u113 Z2549 113),Z3735⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5199,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u109 Z1918 109),(R (R Z7063 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2831 87),(R (R Z4076 u27 27) u91 91)⟩⟩,⟨⟨⟨Z172,Z4604,Z172,Z172⟩,⟨(R (R Z1147 u88 88) u94 94),Z5403,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2099 u120 120),Z7555,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u87 Z336 87),Z4930,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u60 Z1432 60),(R (R Z5665 u27 27) u91 91),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3545⟩,⟨⟨(R u107 Z547 107),(R Z5080 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1778,(R (R Z6722 u30 30) u94 94),Z1778,Z1778⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨Z907,Z5240,Z907,Z907⟩,⟨Z1973,Z7225,Z1973,Z1973⟩,(R u113 Z2924 113),(R (R Z4184 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,(R (R Z5248 u27 27) u91 91),Z923,Z923⟩,⟨Z1982,(R (R Z7257 u30 30) u94 94),Z1982,Z1982⟩,(R Z2942 u105 105)⟩,⟨⟨Z177,Z4648,Z177,Z177⟩,⟨(R u87 Z1190 87),(R Z5434 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2176 u41 41),(R (R Z7733 u30 30) u94 94),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R u128 Z3300 128)⟩,⟨⟨Z344,Z4947,Z344,Z344⟩,⟨Z1456,(R (R Z5672 u27 27) u91 91),Z1456,Z1456⟩,(R u45 Z2333 45),Z3589⟩,⟨⟨Z573,(R (R Z5094 u22 22) u78 78),Z573,Z573⟩,⟨Z1784,(R (R Z6739 u30 30) u94 94),Z1784,Z1784⟩,Z2628,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4422 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z5279,Z993,Z993⟩,⟨(R Z2020 u47 47),(R (R Z7343 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z193,(R Z4751 u78 78),Z193,Z193⟩,⟨(R Z1278 u27 27),(R Z5498 u22 22),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2213 43),(R (R Z7789 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3335⟩,⟨⟨Z392,(R Z4989 u126 126),Z392,Z392⟩,⟨(R Z1515 u94 94),(R (R (R Z5696 u27 27) u91 91) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3652⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1856,(R (R Z6851 u30 30) u94 94),Z1856,Z1856⟩,(R u49 Z2700 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4476 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5351,Z1025,Z1025⟩,⟨(R u56 Z2055 56),(R (R Z7378 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z249,Z4829,Z249,Z249⟩,⟨Z1317,Z5607,Z1317,Z1317⟩,(R u60 (R u43 Z2245 43) 60),Z3433⟩,⟨⟨Z470,Z5011,Z470,Z470⟩,⟨Z1608,(R Z5745 u126 126),Z1608,Z1608⟩,(R u113 Z2516 113),Z3686⟩,⟨⟨(R Z665 u78 78),(R (R Z5170 u78 78) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1883,Z6941,Z1883,Z1883⟩,(R (R Z2781 u120 120) u126 126),Z4012⟩⟩,⟨⟨⟨Z139,(R (R Z4509 u27 27) u91 91),Z139,Z139⟩,⟨(R u87 Z1082 87),Z5374,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2077,(R (R Z7444 u30 30) u94 94),Z2077,Z2077⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z309,(R Z4911 u78 78),Z309,Z309⟩,⟨(R Z1355 u94 94),(R Z5652 u126 126),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2301 45),Z3467⟩,⟨⟨(R Z508 u78 78),(R Z5057 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5806,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2554 113),Z3760⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5207,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1953,Z7079,Z1953,Z1953⟩,(R u56 (R u24 Z2844 24) 56),(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4268 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,(R (R Z5252 u27 27) u91 91),Z928,Z928⟩,⟨Z1986,(R (R Z7294 u16 16) u80 80),Z1986,Z1986⟩,Z2952⟩,⟨⟨Z181,(R Z4688 u126 126),Z181,Z181⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5443 u22 22) u27 27) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2196,(R (R Z7771 u30 30) u94 94),Z2196,Z2196⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z353,(R Z4957 u22 22),Z353,Z353⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R Z5678 u27 27) u91 91) u126 126),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u45 Z2337 45),Z3606⟩,⟨⟨(R Z588 u16 16),(R (R Z5101 u22 22) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1804 43),(R (R Z6777 u16 16) u80 80),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u60 Z2648 60),Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4440,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z5296 u126 126),Z999,Z999⟩,⟨Z2041,(R (R Z7356 u16 16) u80 80),Z2041,Z2041⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u1 Z206 1),(R Z4757 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1299,(R (R Z5589 u27 27) u91 91),Z1299,Z1299⟩,(R u43 Z2224 43),Z3352⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4993 u27 27) u91 91),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1572,(R (R (R Z5707 u27 27) u91 91) u126 126),Z1572,Z1572⟩,(R u49 Z2495 49),Z3658⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1862,Z6881,Z1862,Z1862⟩,(R u113 Z2714 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4486 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,(R (R Z5355 u27 27) u91 91),Z1035,Z1035⟩,⟨(R u56 Z2059 56),(R (R Z7384 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z270 u22 22),(R (R Z4839 u27 27) u91 91),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1327,Z5611,Z1327,Z1327⟩,(R u43 Z2249 43),Z3439⟩,⟨⟨Z477,Z5015,Z477,Z477⟩,⟨(R u87 Z1618 87),Z5761,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2521 113),Z3710⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5176 u78 78) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1887,(R (R Z7003 u30 30) u94 94),Z1887,Z1887⟩,Z2787,(R Z4044 u126 126)⟩⟩,⟨⟨⟨Z158,Z4516,Z158,Z158⟩,⟨Z1128,Z5389,Z1128,Z1128⟩,⟨Z2084,(R (R Z7459 u30 30) u94 94),Z2084,Z2084⟩,Z3211⟩,⟨⟨(R u87 Z329 87),(R Z4920 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1359 u94 94),(R (R Z5656 u27 27) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3493⟩,⟨⟨(R u43 Z516 43),(R Z5066 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1755,Z5842,Z1755,Z1755⟩,(R u113 Z2558 113),Z3764⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5214 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1964,Z7161,Z1964,Z1964⟩,(R u56 Z2852 56),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4308 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z960 u27 27),Z5258,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1990,(R (R Z7305 u16 16) u80 80),Z1990,Z1990⟩,(R u60 Z2959 60)⟩,⟨⟨Z185,(R Z4732 u126 126),Z185,Z185⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5447 u22 22) u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2200,(R (R Z7777 u30 30) u94 94),Z2200,Z2200⟩,Z3321⟩,⟨⟨(R u24 Z363 24),(R Z4965 u22 22),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1489 u30 30),(R (R Z5682 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2357 109),Z3614⟩,⟨⟨Z593,(R Z5119 u78 78),Z593,Z593⟩,⟨(R u107 Z1828 107),Z6786,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2676 u120 120) u124 124),Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R Z5312 u126 126),Z1005,Z1005⟩,⟨(R Z2047 u111 111),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z226 65),Z4774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1305,(R (R Z5593 u27 27) u91 91),Z1305,Z1305⟩,(R u107 Z2230 107),Z3378⟩,⟨⟨(R u65 Z434 65),(R (R Z4997 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1588,Z5711,Z1588,Z1588⟩,(R u113 Z2508 113),Z3672⟩,⟨⟨(R u45 Z627 45),(R Z5151 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1869,Z6895,Z1869,Z1869⟩,(R u113 Z2725 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4491 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5361 u27 27) u91 91) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u56 Z2063 56),(R (R Z7390 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3145 109)⟩,⟨⟨Z285,(R (R Z4843 u27 27) u91 91),Z285,Z285⟩,⟨Z1337,Z5624,Z1337,Z1337⟩,(R u107 Z2269 107),Z3455⟩,⟨⟨Z489,(R Z5027 u126 126),Z489,Z489⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5768,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49),Z3716⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5195,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u45 Z1892 45),(R (R Z7053 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2827,Z4069⟩⟩,⟨⟨⟨Z164,(R Z4584 u126 126),Z164,Z164⟩,⟨(R (R Z1143 u88 88) u94 94),Z5396,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2093,Z7479,Z2093,Z2093⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z333,Z4927,Z333,Z333⟩,⟨(R u60 Z1428 60),(R (R Z5662 u27 27) u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2325 109),Z3517⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1772,Z6713,Z1772,Z1772⟩,(R u113 Z2603 113),Z3771⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1969,(R (R Z7184 u16 16) u80 80),Z1969,Z1969⟩,(R (R u56 Z2861 56) u64 64),(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4348 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u91 91),Z5269,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1994,(R (R Z7318 u16 16) u80 80),Z1994,Z1994⟩,Z2965⟩,⟨⟨Z189,(R (R Z4739 u27 27) u91 91),Z189,Z189⟩,⟨(R u24 (R (R Z1222 u22 22) u23 23) 24),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u24 (R (R Z1222 u22 22) u23 23) 24),(R u24 (R (R Z1222 u22 22) u23 23) 24)⟩,⟨(R Z2204 u105 105),(R (R Z7784 u30 30) u94 94),(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z3325⟩,⟨⟨(R Z375 u16 16),Z4983,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1507,(R (R Z5688 u27 27) u91 91),Z1507,Z1507⟩,(R (R Z2456 u47 47) u64 64),Z3620⟩,⟨⟨Z606,(R (R (R Z5127 u27 27) u78 78) u91 91),Z606,Z606⟩,⟨Z1847,Z6801,Z1847,Z1847⟩,(R u49 Z2687 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4470 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,Z5345,Z1017,Z1017⟩,⟨Z2051,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z2051,Z2051⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z4811 u22 22) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,Z5600,Z1310,Z1310⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3412⟩,⟨⟨(R Z455 u105 105),Z5004,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1601,Z5731,Z1601,Z1601⟩,(R u113 Z2512 113),Z3680⟩,⟨⟨(R u109 Z659 109),(R Z5164 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1876,(R (R Z6928 u16 16) u80 80),Z1876,Z1876⟩,(R u56 Z2745 56),(R (R Z4001 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4505 u27 27) u91 91) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1070 87),Z5365,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2067,Z7401,Z2067,Z2067⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z297 u78 78),Z4868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1348,(R Z5636 u126 126),Z1348,Z1348⟩,(R u107 Z2275 107),Z3462⟩,⟨⟨Z501,(R Z5045 u126 126),Z501,Z501⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5794 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2550 113),Z3739⟩,⟨⟨Z764,Z5200,Z764,Z764⟩,⟨(R u109 Z1925 109),(R (R Z7065 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2833 87),Z4082⟩⟩,⟨⟨⟨Z173,(R Z4616 u126 126),Z173,Z173⟩,⟨(R u87 Z1185 87),Z5407,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2100 u120 120),Z7621,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u87 Z340 87),Z4936,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u60 Z1433 60),(R (R Z5666 u27 27) u91 91),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2329,Z3553⟩,⟨⟨(R u107 Z551 107),(R Z5083 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1779,Z6724,Z1779,Z1779⟩,(R u113 Z2614 113),Z3826⟩,⟨⟨(R Z908 u22 22),Z5242,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1975,(R (R Z7239 u30 30) u94 94),Z1975,Z1975⟩,(R u113 Z2928 113),(R Z4188 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26878 ok26878)
