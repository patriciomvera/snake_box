import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 113255335444515) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 1116998268757901376) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 8781442889593360089100) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885787659) (lf 3490127) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 8264961087021922041886) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 1144052852273938516) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 846774596413046804) (lf 16980484331) (lf 16980484331))) (node (node (lf 5704687637) (lf 3408255) (lf 5704687637) (lf 5704687637)) (node (lf 1107989974220062870) (lf 9298023796645367906344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023641) (lf 1310803) (lf 2023641) (lf 2023641)) (node (lf 16443662515) (lf 7674638258362913259556) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 864791194952532022) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 8855446060660679245876) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (node (lf 1024123) (lf 7674701315354766327856) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906250923) (lf 136350381572180) (lf 15906250923) (lf 15906250923)) (node (lf 13758980235) (lf 8855355999663247949896) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 81373390077966) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13758472331) (lf 3539291) (lf 13758472331) (lf 13758472331)) (node (lf 1089971177462849698) (lf 9150485867354883948574) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965261) (lf 116011094310920) (lf 7583965261) (lf 7583965261)) (node (lf 8523751535) (lf 107762072190996) (lf 8523751535) (lf 8523751535))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 12282159251) (lf 12282159251)) (node (lf 4362543145) (lf 8855446054063609479208) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 950373882396278832) (lf 6510288969) (lf 6510288969)) (node (lf 112434528969722038816768052) (lf 107763145932836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99517145063557) (lf 1135014320695902262) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 843877) (lf 90169080578056) (lf 843877) (lf 843877)) (node (lf 139105067245757) (lf 8560145031993947045938) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877965000844) (lf 1117024662070427760) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 100344827885064449117683724) (lf 9372062992111659581512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803241) (lf 8781451897892126474254) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113259295359110) (lf 3178861) (lf 113259295359110) (lf 113259295359110)) (node (lf 103915996995733) (lf 9150593953745941037086) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229322191048) (lf 9395920908) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1080995317913796814) (lf 103366039699506) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671579275) (lf 864783498371137576) (lf 10671579275) (lf 10671579275)) (node (lf 4362592311) (lf 9297978767246163886132) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1728700) (lf 1827037) (lf 1827037)) (node (lf 8121147495) (lf 8560090982201348735014) (lf 8121147495) (lf 8121147495))) (node (node (lf 1035927981061849222) (lf 1080969471201902627) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878448541828) (lf 8855446061760190873654) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 97865662087176) (lf 1990851) (lf 1990851)) (node (lf 14093884494345342271550) (lf 1062953978281427006) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 73735) (lf 3375433) (lf 73735) (lf 73735)) (node (lf 4228210703) (lf 9297915704756752678942) (lf 4228210703) (lf 4228210703)) (node (lf 100949364644900102929465414) (lf 1117005965339295822) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1098966279941685268) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331226120) (lf 3408249) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 31339772796967) (lf 9297969753449839362088) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 950367283447365652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 1071984265401319528) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88521357582479) (lf 927848737702264884) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228309023) (lf 9371846808334429126708) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 15839420524) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393833) (lf 1044938479052324906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57728185999397) (lf 109956800512067) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 9298059838636526469184) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 6493893502061884063756) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 134153170223166) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 1008919579315667022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 9150593972437638709312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 855787292689154060) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3424597) (lf 11476770955) (lf 11476770955)) (node (lf 16174686377) (lf 9371765731446508404766) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 9298276029010826690656) (lf 5436465229) (lf 5436465229)) (node (lf 16175177957) (lf 103364025581588) (lf 16175177957) (lf 16175177957))) (node (node (lf 98966046916740) (lf 3539327) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279136309) (lf 9371846801737359360040) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728663) (lf 116009483042852) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 7010564478907416199204) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 927848737836482614) (lf 1351843) (lf 1351843)) (node (lf 106115691421873) (lf 9150666023434607001652) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 8560226095687728234544) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 1409392645) (lf 1409392645)) (node (lf 12685025445) (lf 138549404860500) (lf 12685025445) (lf 12685025445)) (node (lf 1679437) (lf 9298086864632337252424) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 10738581518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2080497675) (lf 3440993) (lf 2080497675) (lf 2080497675)) (node (lf 31339638579237) (lf 9150503881753393463326) (lf 31339638579237) (lf 31339638579237)) (node (lf 7584096337) (lf 14161084424) (lf 7584096337) (lf 7584096337)) (node (lf 69826438291535) (lf 129752305074196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 819742003734659206) (lf 89620801552414) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94300641436780481776877608) (lf 9150666016837537234984) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 729161) (lf 1062965522482430002) (lf 729161) (lf 729161)) (node (lf 139104664576181) (lf 130852890460196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8855337975369133785142) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 8560036922513145774088) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 130854501072952) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 4228259883) (lf 1144050657881211000) (lf 4228259883) (lf 4228259883)) (node (lf 112713566560397) (lf 1080976068271833164) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 936852086116188174) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3288457229) (lf 3285391) (lf 3288457229) (lf 3288457229)) (node (lf 134702322573461) (lf 9298239963929923944478) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898653896) (lf 116008006647822) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 104466222415934) (lf 1974385) (lf 1974385))) (node (node (lf 19059671060) (lf 92369916166184) (lf 19059671060) (lf 19059671060)) (node (lf 4362592311) (lf 7600923348458071916596) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 936853182473699390) (lf 1810587) (lf 1810587)) (node (lf 8523800631) (lf 11140530214) (lf 8523800631) (lf 8523800631))) (node (node (lf 22542605918217) (lf 1116998268757737507) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912794631) (lf 9150666024534118629430) (lf 6912794631) (lf 6912794631)) (node (lf 1876069) (lf 882808890184990728) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 13154877508) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598025) (lf 3490121) (lf 598025) (lf 598025)) (node (lf 7449600039) (lf 7379508364282998194206) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644899552838074382) (lf 9150666037728258162766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 846766899831537684) (lf 16846250155) (lf 16846250155))) (node (node (lf 10109185075051545919507) (lf 3506553) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93696104730989123407855654) (lf 8264961092519480180776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974937) (lf 1071972719723921428) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 16375873652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191075032088930599054) (lf 107214463991860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691372703) (lf 9298077846437966217268) (lf 106115691372703) (lf 106115691372703)) (node (lf 761941) (lf 6493884492663606050824) (lf 761941) (lf 761941)) (node (lf 13872496543863466033208) (lf 104465013653546) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57727649128457) (lf 1117002671837872200) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 8265060184905422045248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 720657313635139596) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 130855037943876) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 123151745450019) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9298239982621621616704) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 104463000387596) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 864777995511398430) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 9372063014101892137072) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 1098959680723943444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 188435) (lf 756691601501478942) (lf 188435) (lf 188435)) (node (lf 3825655849) (lf 9298077839840896450600) (lf 3825655849) (lf 3825655849)) (node (lf 1630359) (lf 14161313828) (lf 1630359) (lf 1630359)) (node (lf 68727597867109) (lf 855774093315080228) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1351717) (lf 107214598209590) (lf 1351717) (lf 1351717)) (node (lf 869299194305052832) (lf 9372062981116543303732) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457315920) (lf 855771899257929736) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1144052860663513322) (lf 130853695766576) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 15906349233) (lf 139648916504660) (lf 15906349233) (lf 15906349233)) (node (lf 42336231399437) (lf 1135017065582329928) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 91268994875406) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5301854223) (lf 3539297) (lf 5301854223) (lf 5301854223)) (node (lf 64324987412517) (lf 9150512888952648220702) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573321) (lf 950357387305697292) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 103365234393126) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5973155861) (lf 1080971123556745246) (lf 5973155861) (lf 5973155861)) (node (lf 172631513251882) (lf 9372062974519473537064) (lf 172631513251882) (lf 172631513251882)) (node (lf 16711885001) (lf 129756532932664) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 93469628776486) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120682653817520134) (lf 105558753935395) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 927841584434233398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 7674611221371986198536) (lf 1876131) (lf 1876131)) (node (lf 1139548161054572732) (lf 12751192120) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 3288653839) (lf 7084306415907579953182) (lf 3288653839) (lf 3288653839)) (node (lf 8707854109071898132676) (lf 8855446073854818779212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 114358739402766) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5436219407) (lf 3482023) (lf 5436219407) (lf 5436219407)) (node (lf 846776247694688404) (lf 9372080983420424912926) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 679955) (lf 14161133582) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 12751994942) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302559) (lf 1116999921246863400) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 9150449850652492824628) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 950373883738456132) (lf 1728667) (lf 1728667)) (node (lf 16712130791) (lf 8781587019075087368230) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727649128487) (lf 1135012670153392192) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 9372062982216054931510) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 7674701293364533772296) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 13960183888) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 110512261111941) (lf 3375437) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142328850567661928462) (lf 8264952079822667284510) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 113813078204559) (lf 1117015860944044116) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930661) (lf 6567788569145960087572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 9371765736944066543656) (lf 105015642841255) (lf 105015642841255)) (node (lf 679959) (lf 93469226459178) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 7674593222366639472676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140077751713934) (lf 1080962874132160564) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565935550622) (lf 8855364995867386429492) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305037) (lf 6124958618387998687240) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437736) (lf 103365904629808) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 97318121824421) (lf 112161125466188) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 9371864829330008408128) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 792721504743063564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 134155988795496) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 128654337392778) (lf 131948912214051) (lf 128654337392778) (lf 128654337392778)) (node (lf 7181262859) (lf 9372081002112122585152) (lf 7181262859) (lf 7181262859)) (node (lf 66528037642313) (lf 666610813934665742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 9298023791147809767454) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843418185) (lf 950337595827666952) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 1098981673104474132) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080563219) (lf 819744752982736926) (lf 2080563219) (lf 2080563219)) (node (lf 66524816023605) (lf 1080956277062533160) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288981) (lf 950363986120392742) (lf 6510288981) (lf 6510288981)) (node (lf 66528305913909) (lf 11006312484) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10773348927598900822020) (lf 1080963973643788342) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115489988768) (lf 7600923349557583544374) (lf 106115489988768) (lf 106115489988768)) (node (lf 8302034753247350751392) (lf 10738532360) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065756252) (lf 1098976173398360114) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 11074084997) (lf 11074084997)) (node (lf 15906349197) (lf 1117015865977405536) (lf 15906349197) (lf 15906349197)) (node (lf 59928820162573) (lf 9150666034429723279432) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 846773496498749454) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955787) (lf 3178857) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864341) (lf 1080950779504394270) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 950373879980359692) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 96767761121328) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330573028832359645192) (lf 1144021518340046878) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 16980123837) (lf 819754093865517108) (lf 16980123837) (lf 16980123837)) (node (lf 1007709) (lf 116012436914256) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980596) (lf 8707655927592038826022) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819747502366670982) (lf 1008911876090232867) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1026932878649893058) (lf 1080963973643927606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892515) (lf 7010555456314998652936) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 15972810808) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (node (lf 7449485327) (lf 756691604454309918) (lf 7449485327) (lf 7449485327)) (node (lf 8707854107422429315212) (lf 9298276018015710412876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 87970862792724) (lf 7315742763) (lf 7315742763))) (node (node (lf 5436219401) (lf 3277173) (lf 5436219401) (lf 5436219401)) (node (lf 9002857884217955877012) (lf 810740297540993064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 950357387842568212) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1044949473497514064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777367054) (lf 878301994975412276) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341879) (lf 900818887158333492) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 14161674320) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 8560090984400371990570) (lf 17114783975) (lf 17114783975))) (node (node (lf 31339370061861) (lf 918844288233209928) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259987013) (lf 900825484228100160) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 114358336749576) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 16376103028) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812293645844612) (lf 3359055) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703081) (lf 9371756724247253647390) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 1135039055815114836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590604) (lf 792714902036152340) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 434197) (lf 3506557) (lf 434197) (lf 434197)) (node (lf 855784546461073558) (lf 864783493069537320) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038938879508502) (lf 116012436684880) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919390896) (lf 846770199440212004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 123158188531870) (lf 1135006073083625524) (lf 123158188531870) (lf 123158188531870)) (node (lf 1581121) (lf 1080962874132299828) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 639585917635510280) (lf 794719) (lf 794719)) (node (lf 136905574121688) (lf 11811618864) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 128104984289447) (lf 1080976073842098252) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 9298086860234290741312) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 91268860657676) (lf 16040927463) (lf 16040927463)) (lf 3522841))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 113260637093966) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 1135012667535818816) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 96766418878476) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3539279) (lf 5033271307) (lf 5033271307)) (node (lf 7583703081) (lf 8855256897381701435422) (lf 7583703081) (lf 7583703081)) (node (lf 44535523156041) (lf 9150666047623862812768) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 7010564470111323176980) (lf 15906726093) (lf 15906726093))) (node (node (lf 98966046916740) (lf 3441023) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 9371810772940340330536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 1728672) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 878307492667850806) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 9150593965840568942644) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 666607515399782408) (lf 1827023) (lf 1827023)) (node (lf 1040507) (lf 8781505959779352690736) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 12684976293) (lf 136347495596099) (lf 12684976293) (lf 12684976293)) (node (lf 15772278987) (lf 9371864833728054919240) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 792721504877281294) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758472325) (lf 3318163) (lf 13758472325) (lf 13758472325)) (node (lf 1089970077883973778) (lf 9298059819944828796958) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62128917192777) (lf 1044951121154342920) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 9002947938064399990804) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023593) (lf 9150593959243499175976) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 14161412144) (lf 8120967257) (lf 8120967257)) (node (lf 112434676543674628493180980) (lf 114360215797796) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12148056197) (lf 1144021519950659638) (lf 12148056197) (lf 12148056197)) (node (lf 1614019) (lf 9298023804341949300790) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 6494001586253917896712) (lf 942187) (lf 942187)) (node (lf 139105067180221) (lf 104465550524466) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877562298508) (lf 1135039060579942512) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100344827939109294114947084) (lf 927853679062138956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 103363622928398) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113260302033034) (lf 3195245) (lf 113260302033034) (lf 113260302033034)) (node (lf 134702859460787) (lf 9298167906335885885470) (lf 134702859460787) (lf 134702859460787)) (node (lf 1080978823360118984) (lf 950340894765252622) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1144046262788374734) (lf 11946688562) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 86871821664394) (lf 878307491728326696) (lf 86871821664394) (lf 86871821664394)) (node (lf 532543) (lf 9371765743541136310324) (lf 532543) (lf 532543)) (node (lf 1810643) (lf 1827004) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 855775192826708006) (lf 8121147447) (lf 8121147447))) (node (node (lf 1384489) (lf 1080969474624847936) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9150593966940080570422) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 103363220275208) (lf 1990819) (lf 1990819)) (node (lf 115457101795695841518534718) (lf 12752224318) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2751537159) (lf 3408201) (lf 2751537159) (lf 2751537159)) (node (lf 7449600043) (lf 9371702681051725103134) (lf 7449600043) (lf 7449600043)) (node (lf 100948774286038799349235726) (lf 1135020364117213262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 10738630676) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023082331209736) (lf 3424633) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 34638441930791) (lf 9371756729744811786280) (lf 34638441930791) (lf 34638441930791)) (node (lf 729171) (lf 950373880517230612) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 15570567272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014166282391) (lf 98961684070435) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341879) (lf 918833285667848244) (lf 8523341879) (lf 8523341879)) (node (lf 794717) (lf 15973638254) (lf 794717) (lf 794717)) (node (lf 66528440295481) (lf 1062952877561839658) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57727112224777) (lf 109964249694280) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9371846814931498893376) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 846754804666581004) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 8560226106682844512324) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 1117005970372755534) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262138234951729288) (lf 9298167925027583557696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 936852085981970444) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3473749) (lf 13624254603) (lf 13624254603)) (node (lf 16174817457) (lf 7379562407478526738462) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412361) (lf 9372063005305799114848) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 882786895388934164) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 98966046916740) (lf 107212987195422) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953558569) (lf 918826688598081576) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827015) (lf 1044951123033391140) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 9002812838871671652388) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1368227) (lf 100061195714595) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 9298239976024551850036) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517712) (lf 8781316786604770230280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599019) (lf 8781587024572645507120) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 11879620749) (lf 138546787287107) (lf 11879620749) (lf 11879620749)) (node (lf 44535388921925) (lf 1008916274136907848) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404841) (lf 90169483231246) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301723147) (lf 3473761) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579221) (lf 9298077834343338311710) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858317001) (lf 950340894631034892) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449927759) (lf 130851816718356) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675913) (lf 86867056287774) (lf 1543675913) (lf 1543675913)) (node (lf 4228276267) (lf 9298239969427482083368) (lf 4228276267) (lf 4228276267)) (node (lf 991321) (lf 14161428530) (lf 991321) (lf 991321)) (node (lf 139104933028069) (lf 134151425392676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691323431) (lf 918841539252813888) (lf 3691323431) (lf 3691323431)) (node (lf 46734412161093) (lf 9298059833138968330294) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 134153036005432) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (node (lf 3288686607) (lf 1144052856904466556) (lf 3288686607) (lf 3288686607)) (node (lf 114912724033677) (lf 1117004865827668044) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 12617629710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435940877) (lf 3375473) (lf 5435940877) (lf 5435940877)) (node (lf 134702859460773) (lf 9372026940224896368670) (lf 134702859460773) (lf 134702859460773)) (node (lf 696403) (lf 116011094360078) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 107764757299268) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 19059671052) (lf 92364614426664) (lf 19059671052) (lf 19059671052)) (node (lf 35738356211743) (lf 864790090139303988) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 1071972722542493758) (lf 2056415) (lf 2056415)) (node (lf 7986798647) (lf 855787294433984550) (lf 7986798647) (lf 7986798647))) (node (node (lf 57727112241189) (lf 1116998271643877440) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 9298239977124063477814) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 936852085713534984) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443547838) (lf 1044949475376562256) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4899282953) (lf 3539273) (lf 4899282953) (lf 4899282953)) (node (lf 7449403407) (lf 7527082316872943042590) (lf 7449403407) (lf 7449403407)) (node (lf 131405666967755) (lf 9298239990318203011150) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 7674584206371291693076) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8855256902879259574312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 14161182740) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 6494001601647080685604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140627843104918) (lf 1008905283517022260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117047) (lf 9371864822732938641460) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369933) (lf 7674476113383164837896) (lf 8389369933) (lf 8389369933)) (node (lf 113643491687329514818043960) (lf 8781587021274110623786) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57728185999369) (lf 1135017070347386952) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 8855355995265201438784) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 6567707499954620760076) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 8781695128555888640080) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 352267) (lf 123156241842260) (lf 352267) (lf 352267)) (node (lf 5302231115) (lf 9372026958916594040896) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 107761535320076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 6510223439) (lf 9372081032898448162936) (lf 6510223439) (lf 6510223439)) (node (lf 16980484325) (lf 9932570644) (lf 16980484325) (lf 16980484325))) (node (node (lf 253975) (lf 756691603313459230) (lf 253975) (lf 253975)) (node (lf 66524279136297) (lf 9371864816135868874792) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 11006631972) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 936838887815708708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10773132748219717271556) (lf 1008913531129298998) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 106115624304816) (lf 9372080995515052818484) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709890896033) (lf 936836692550746120) (lf 123709890896033) (lf 123709890896033)) (node (lf 2072701) (lf 134152230699056) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 12684927117) (lf 139646433132611) (lf 12684927117) (lf 12684927117)) (node (lf 59928551710733) (lf 1144024264971288648) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 6494019603950962294798) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 647183) (lf 3162467) (lf 647183) (lf 647183)) (node (lf 64324987412501) (lf 9298086841542593069086) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595529) (lf 103363488931852) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 11141382182) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1261038683465875464) (lf 1116999920575774750) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1414197357364789290) (lf 9372080988917983051816) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 778333) (lf 130856044576824) (lf 778333) (lf 778333)) (node (lf 1135043461982863588) (lf 792724797640802342) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 100616656707719) (lf 105564055699520) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 8855364996966898057270) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 93467615510536) (lf 1925351) (lf 1925351)) (node (lf 1139548160517701820) (lf 13959299128) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 7449485351) (lf 7379454321087469649950) (lf 7449485351) (lf 7449485351)) (node (lf 8117504253868195217548) (lf 9150593979034708475980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 130851414065166) (lf 1925227) (lf 1925227))) (node (node (lf 3288440841) (lf 3506545) (lf 3288440841) (lf 3288440841)) (node (lf 1098981675319574692) (lf 6715425583125804515368) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728707) (lf 116009215361044) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 936856485370658884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1288081172555022350) (lf 1134999476013858856) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 69823350956063) (lf 9298023803242437673012) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 1062965523690389572) (lf 2056395) (lf 2056395)) (node (lf 16712130743) (lf 114360350015526) (lf 16712130743) (lf 16712130743))) (node (node (lf 31338833174537) (lf 1135014321366990912) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 9372080996614564446262) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 104462731952136) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 15570796648) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92368171745412) (lf 3391821) (lf 92368171745412) (lf 92368171745412)) (node (lf 1450033) (lf 8855247890182446678046) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 1135030259721961556) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 6567806583544469602324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 7379562412976084877352) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 116010423418930) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 8560036937906308562980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123708011454623) (lf 1116991674574110772) (lf 123708011454623) (lf 123708011454623)) (node (lf 139650863194294) (lf 9150512901047276126260) (lf 139650863194294) (lf 139650863194294)) (node (lf 16980386013) (lf 6272532570977943535624) (lf 16980386013) (lf 16980386013)) (node (lf 136905708437720) (lf 855780690384846896) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 92919941079177) (lf 112155823800387) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 927847081992372288) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 936836692819181580) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 134156391448686) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 11879669925) (lf 131948912214083) (lf 11879669925) (lf 11879669925)) (node (lf 99740291179273090748661770) (lf 7600977402648716738632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 7010429358823966933006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 106507) (lf 3391835) (lf 106507) (lf 106507)) (node (lf 133602945179827) (lf 9371810767442782191646) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448841) (lf 950340894362599432) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 12617678868) (lf 1957999) (lf 1957999))) (node (node (lf 2080563207) (lf 878301993499017246) (lf 2080563207) (lf 2080563207)) (node (lf 3825639465) (lf 1116985074618368040) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 14161330214) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300565) (lf 1098981674178215972) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12148088997) (lf 1080971125167358006) (lf 12148088997) (lf 12148088997)) (node (lf 1597507) (lf 864791189650931766) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 6125057697579801018376) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436586065690716) (lf 11945836594) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 13221568645) (lf 13221568645)) (node (lf 846773498378748044) (lf 1135030262339436640) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 59928551661581) (lf 9298239987019668127816) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 7674638246268285353998) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124955783) (lf 3211625) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 1116979577060229150) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 1062926485121818636) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 936845490254381104) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056277933637640) (lf 810740302842593320) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16980091061) (lf 8264961099116549947444) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 130856045215854) (lf 680011) (lf 680011)) (node (lf 1135043461982748852) (lf 8781442903887011250214) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1035927981128999074) (lf 1008911880586788928) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 918844288368394372) (lf 1116992771199762486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990891) (lf 7674638242969750470664) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 16375513144) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 4228210727) (lf 8264898036627138740254) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898083468) (lf 9372062994310682837068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7181262891) (lf 103364831641620) (lf 7181262891) (lf 7181262891))) (node (node (lf 1225023080049508360) (lf 3342709) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1098981675319459988) (lf 8264952085320225423400) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632900) (lf 116008409301012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225344864161882050265136) (lf 1062963872007028816) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 88521357615255) (lf 864790095440904244) (lf 88521357615255) (lf 88521357615255)) (node (lf 516127) (lf 8855337974269622157364) (lf 516127) (lf 516127)) (node (lf 1810525) (lf 1071984268823871592) (lf 1810525) (lf 1810525)) (node (lf 17114783927) (lf 103365501976618) (lf 17114783927) (lf 17114783927))) (node (node (lf 26940786647049) (lf 927851487487967304) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8781587032269226901566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438189190) (lf 3408207) (lf 109962438189190) (lf 109962438189190)) (node (lf 532529) (lf 7084369466302363254814) (lf 532529) (lf 532529)) (node (lf 8781650092566125297806) (lf 1144046255204073556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 846773496901402644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 696341) (lf 3539325) (lf 696341) (lf 696341)) (node (lf 1107989974220161190) (lf 8265006128515753967656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777875) (lf 129756533358700) (lf 1777875) (lf 1777875)) (node (lf 1085498367650955440) (lf 93469494558756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 123158188531870) (lf 1135014320561684532) (lf 123158188531870) (lf 123158188531870)) (node (lf 35738356228145) (lf 1116991671688134708) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 846754804398145544) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 936852088397889584) (lf 2056315) (lf 2056315))) (node (node (lf 128104447402121) (lf 1117004870861127756) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 9371873836529263165504) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 93467883945996) (lf 16577798375) (lf 16577798375)) (lf 3375389))))) (node (node (node (node (node (lf 1106053) (lf 3522845) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 113255335444547) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443769540) (lf 1144019866924777536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3375445) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 9150404802561591132190) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412365) (lf 9298240000213807661152) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 9002812830075578630164) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10000416900) (lf 3473791) (lf 10000416900) (lf 10000416900)) (node (lf 35737953558581) (lf 900812290088566824) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728711) (lf 1826976) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 96768029491236) (lf 16846315699) (lf 16846315699))) (node (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 9298167918430513791028) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 846758102933078024) (lf 2089183) (lf 2089183)) (node (lf 1007723) (lf 104465416306736) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 2483101701) (lf 2483101701)) (node (lf 11476967565) (lf 136352529055828) (lf 11476967565) (lf 11476967565)) (node (lf 13893197963) (lf 927851480038883400) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 103364831592462) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112159649513604) (lf 3375457) (lf 112159649513604) (lf 112159649513604)) (node (lf 1089971177395601554) (lf 918821191039942686) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223433) (lf 1071972718918615048) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324303) (lf 114359142055956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282224791) (lf 927848736225869854) (lf 12282224791) (lf 12282224791)) (node (lf 8120705081) (lf 9298167911833444024360) (lf 8120705081) (lf 8120705081)) (node (lf 794713) (lf 14966718512) (lf 794713) (lf 794713)) (node (lf 139104933028083) (lf 127554355527716) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15369412773) (lf 900825489529700416) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 9371810780636921724982) (lf 1630403) (lf 1630403)) (node (lf 942115) (lf 747672308692598792) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 134152364916786) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877964951692) (lf 1144046259834699888) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100344827939109294114897932) (lf 8855365009061525962828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835670185) (lf 1071934784022183950) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113260302033030) (lf 3244397) (lf 113260302033030) (lf 113260302033030)) (node (lf 99517816152213) (lf 9371954882630858309662) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898670284) (lf 950349690858405902) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144046262788341966) (lf 12617777208) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 19059081228) (lf 900827139132686376) (lf 19059081228) (lf 19059081228)) (node (lf 4362592287) (lf 7379562419573154644020) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 936853181668393022) (lf 1810635) (lf 1810635)) (node (lf 8523800691) (lf 936839987327336486) (lf 8523800691) (lf 8523800691))) (node (node (lf 26940786663461) (lf 1080969471201927232) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 9298167919530025418806) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 1044909887320424456) (lf 1597603) (lf 1597603)) (node (lf 140204578889967) (lf 936856487249707076) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 73733) (lf 3424585) (lf 73733) (lf 73733)) (node (lf 7449436175) (lf 6715425577628246376478) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465358) (lf 1144027563506171982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 6567779561946705330196) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 7084369471799921393704) (lf 34638307680295) (lf 34638307680295)) (node (lf 778329) (lf 1044951121959649300) (lf 778329) (lf 778329)) (node (lf 132507192107217) (lf 15839002732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282383) (lf 98966985932852) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672799) (lf 8265060178308352278580) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 5239505895649074839560) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 1071960076816597034) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31339370061833) (lf 1008916280780783688) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 7600977398250670227520) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 7674485122781442850828) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 114362363281476) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957384) (lf 1135020368882270286) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262142083443769480) (lf 9371954901322555981888) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 12617613324) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3490133) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607913) (lf 7527136360068471586846) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434569) (lf 9372081019704308629600) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980517101) (lf 936830091722686484) (lf 16980517101) (lf 16980517101))) (node (node (lf 12080816260) (lf 13086916643) (lf 12080816260) (lf 12080816260)) (node (lf 4362543159) (lf 8265060171711282511912) (lf 4362543159) (lf 4362543159)) (node (lf 2023647) (lf 1071972720797663268) (lf 2023647) (lf 2023647)) (node (lf 66528306159701) (lf 97867541135396) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1400995) (lf 100066497560630) (lf 1400995) (lf 1400995)) (node (lf 106115691323553) (lf 9372026952319524274228) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 81372987424776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816755) (lf 114361021104176) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (node (lf 15906250917) (lf 138551552344148) (lf 15906250917) (lf 15906250917)) (node (lf 44535388921869) (lf 1080973869248577608) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 6494001589552452780046) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301723143) (lf 3490145) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864371) (lf 927828390294700062) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573325) (lf 87970326142988) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735119) (lf 134150351650836) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825393673) (lf 107212987596830) (lf 3825393673) (lf 3825393673)) (node (lf 172631513350194) (lf 9372026945722454507560) (lf 172631513350194) (lf 172631513350194)) (node (lf 15101272265) (lf 14161510456) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028021) (lf 6494019617145101828134) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691307015) (lf 927847087293972544) (lf 3691307015) (lf 3691307015)) (node (lf 97926681079912863791333380) (lf 918834385179476022) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 6494019600652427411464) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 1540152) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (node (lf 7449485355) (lf 6641584558137745408030) (lf 7449485355) (lf 7449485355)) (node (lf 130306155323533) (lf 1135019264605585484) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 104463134605326) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288457225) (lf 3441009) (lf 3288457225) (lf 3288457225)) (node (lf 134702859460757) (lf 9298275992726942973982) (lf 134702859460757) (lf 134702859460757)) (node (lf 680003) (lf 950363984509779982) (lf 680003) (lf 680003)) (node (lf 62129856946225) (lf 114361827065936) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 156136825323532) (lf 107213658685480) (lf 156136825323532) (lf 156136825323532)) (node (lf 69823350956087) (lf 8265006135112823734324) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 14161526846) (lf 1728715) (lf 1728715)) (node (lf 16712130803) (lf 12617826342) (lf 16712130803) (lf 16712130803))) (node (node (lf 31339370061863) (lf 1116998268757762112) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 9372026953419035902006) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1044938476770623496) (lf 7852597349) (lf 7852597349)) (node (lf 1148555359906676926) (lf 1062963873886077008) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4899282953) (lf 3260747) (lf 4899282953) (lf 4899282953)) (node (lf 7449600015) (lf 7600869293167915466782) (lf 7449600015) (lf 7449600015)) (node (lf 131405666967751) (lf 9298276019115222040654) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 9002749779680795328532) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 9150404808059149271080) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680007) (lf 91270203203622) (lf 680007) (lf 680007)) (node (lf 132507191877809) (lf 6567788577942053109796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140627843104910) (lf 1008913530995081268) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 927840484922605620) (lf 140200686117023) (lf 140200686117023)) (node (lf 761933) (lf 76974940848136) (lf 761933) (lf 761933)) (node (lf 13872496543862660726840) (lf 114360618450986) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 89464347790445215167578120) (lf 1144024269602144328) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135754527527676485861384) (lf 9150503900445091135552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 7674512144379207122956) (lf 16443547813) (lf 16443547813)) (node (lf 3391763) (lf 127557308317776) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 876587) (lf 123151745450051) (lf 876587) (lf 876587)) (node (lf 7181295691) (lf 9298276011418640646208) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642341) (lf 114358605185036) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 8855301933377975222302) (lf 7717969971) (lf 7717969971)) (node (lf 7583965263) (lf 630578720192692232) (lf 7583965263) (lf 7583965263)) (node (lf 15906676941) (lf 936852086518841364) (lf 15906676941) (lf 15906676941))) (node (node (lf 188423) (lf 810737553727979550) (lf 188423) (lf 188423)) (node (lf 8120639543) (lf 9298086847040151207976) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002143725928598) (lf 116009617260582) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867061) (lf 1044925280483213348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10773348927599102173218) (lf 1080963973643681827) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115624304800) (lf 7379562420672666271798) (lf 106115624304800) (lf 106115624304800)) (node (lf 123709622460577) (lf 1071944681372106760) (lf 123709622460577) (lf 123709622460577)) (node (lf 68727732084845) (lf 103366038847538) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 15906349221) (lf 139651063988308) (lf 15906349221) (lf 15906349221)) (node (lf 59928820162629) (lf 8855446071655795523656) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 846770197963816974) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301723147) (lf 3309923) (lf 5301723147) (lf 5301723147)) (node (lf 31339638464533) (lf 9371873817837565493278) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353743) (lf 882782498349154316) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 103365502828586) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1261056275651919880) (lf 1134996726899245086) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559221) (lf 7084369478396991160372) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 1728568) (lf 761939) (lf 761939)) (node (lf 1135043461982863540) (lf 7674638259462424887334) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 127005875314855) (lf 105558753960000) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713432342661) (lf 9298086854736732602422) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 792708304966385672) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 15570108472) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 4228259855) (lf 7527028273677414498334) (lf 4228259855) (lf 4228259855)) (node (lf 8707800064226900869260) (lf 9298167931624653324364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 738678309751390228) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 3178869) (lf 5435924489) (lf 5435924489)) (node (lf 1098981675319574676) (lf 7084360464600666636328) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990867) (lf 950349691261059092) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 1071964474192019524) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1288081174635470870) (lf 1135014319756378152) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516151) (lf 9371810779537410097204) (lf 516151) (lf 516151)) (node (lf 1663131) (lf 1098994320709419076) (lf 1663131) (lf 1663131)) (node (lf 17114783987) (lf 846773498377797674) (lf 17114783987) (lf 17114783987))) (node (node (lf 57728185999399) (lf 1144019869408149568) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486430125394151096454) (lf 7527172407557188288576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 15839232108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960357789828) (lf 3440973) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477609) (lf 9150395795362336374814) (lf 4362477609) (lf 4362477609)) (node (lf 131405532684431) (lf 1144037459110920276) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 93468420816916) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 172051) (lf 3416479) (lf 172051) (lf 172051)) (node (lf 135802505322675) (lf 7527136365566029725736) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 14161281080) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 91270471270436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12886220958) (lf 1116999922052169780) (lf 12886220958) (lf 12886220958)) (node (lf 139650863194270) (lf 9298086853637220974644) (lf 139650863194270) (lf 139650863194270)) (node (lf 16980353229) (lf 6493893499862860808200) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 936845484885475376) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 128104447402149) (lf 112163272949836) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 8855365002464456196160) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 10738565132) (lf 7449944167) (lf 7449944167)) (lf 3473689)))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 12685025451) (lf 131954482479188) (lf 12685025451) (lf 12685025451)) (node (lf 13893214411) (lf 918844280784126024) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 7674512145478718750734) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 133602945163411) (lf 900806792530427934) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192781) (lf 950356287525617672) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211051) (lf 104463537258516) (lf 7584211051) (lf 7584211051))) (node (node (lf 3691241495) (lf 864780749256523806) (lf 3691241495) (lf 3691241495)) (node (lf 66524279119913) (lf 1134999473396285480) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901717) (lf 14161362986) (lf 8120901717) (lf 8120901717)) (node (lf 68727329169461) (lf 12617809956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11342749829) (lf 1116999922186387510) (lf 11342749829) (lf 11342749829)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 1013431976714698912) (lf 6493992579054663139336) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14020088513050675347548) (lf 1062952878098710578) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877965000868) (lf 1135030264486920288) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939109294114947140) (lf 9372026963314640552008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 8781442890692871716878) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86871016292486) (lf 3228009) (lf 86871016292486) (lf 86871016292486)) (node (lf 11363716797751741530132) (lf 1134993975838146590) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 132506252353737) (lf 1071933684510777356) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 1098975076840013872) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261056277933621256) (lf 819747502097350696) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 138551351550132) (lf 8855256909476329340980) (lf 138551351550132) (lf 138551351550132)) (node (lf 1007691) (lf 134154580099188) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 96768163708966) (lf 2023543) (lf 2023543))) (node (node (lf 1035920284480454790) (lf 1008911876090257472) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 1135007169977679926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 8560081958509419560968) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902398014) (lf 936853188714823742) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2886000655) (lf 8855193846986918133790) (lf 2886000655) (lf 2886000655)) (node (lf 1695823) (lf 1008919572671791182) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1044923084413141012) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457404407816) (lf 3252619) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1499191) (lf 8855247895680004816936) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 116011094409236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 1098992669026058320) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88521357615247) (lf 878307492533633076) (lf 88521357615247) (lf 88521357615247)) (node (lf 1040447) (lf 9150485879449511854132) (lf 1040447) (lf 1040447)) (node (lf 6510321749) (lf 15570985064) (lf 6510321749) (lf 6510321749)) (node (lf 16577781943) (lf 11408965674) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727649128485) (lf 109956800512035) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 8855337980866691924032) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 130851011411976) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 127556100358206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109962438189188) (lf 3440975) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583834161) (lf 7527091324072197799966) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 1135043453861691476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177963) (lf 96766955749396) (lf 16175177963) (lf 16175177963))) (node (node (lf 5704687637) (lf 3359103) (lf 5704687637) (lf 5704687637)) (node (lf 1107989974220161174) (lf 8855301938875533361192) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827033) (lf 130856044986478) (lf 1827033) (lf 1827033)) (node (lf 1085497268139327664) (lf 792723698129174564) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 123158188531870) (lf 1144013272338382900) (lf 123158188531870) (lf 123158188531870)) (node (lf 1441187619047669808) (lf 1135006070466052148) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 7010402333927667777544) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 1071960077219250224) (lf 8523849851) (lf 8523849851))) (node (node (lf 97318121808009) (lf 1135019269370642508) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 1008911876090396736) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 846773496364531724) (lf 15638257863) (lf 15638257863)) (lf 3391773))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957412) (lf 113262784577614) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7969930299079227113608) (lf 8855446067257749012544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 9395699724) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3391829) (lf 10403029131) (lf 10403029131)) (node (lf 12953460905) (lf 9297978755151535980574) (lf 12953460905) (lf 12953460905)) (node (lf 62127843434573) (lf 9372026976508780085344) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 97866467393556) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12080816274) (lf 3506559) (lf 12080816274) (lf 12080816274)) (node (lf 3825655861) (lf 9298059825442386935848) (lf 3825655861) (lf 3825655861)) (node (lf 2023635) (lf 90165523972132) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 801730897383931940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 918841538581725238) (lf 417827) (lf 417827)) (node (lf 175926222979120) (lf 9371954894725486215220) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826975) (lf 7231790284410349322248) (lf 1826975) (lf 1826975)) (node (lf 17114833147) (lf 107763951239216) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 15906349227) (lf 138546787287075) (lf 15906349227) (lf 15906349227)) (node (lf 8634004080183119200394) (lf 8855365006862502707272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205353373736) (lf 936836692953399310) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8855355976573503766558) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 9127485448) (lf 7583965257) (lf 7583965257)) (node (lf 8523735147) (lf 127553281785876) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282159239) (lf 86867056025630) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 9371954888128416448552) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 950367285460631602) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 129753378816036) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8412526037914533249156) (lf 900827140743299136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 900819986669961270) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 7674593206973476683784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 104466221613112) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 3288686631) (lf 1135043458626453624) (lf 3288686631) (lf 3288686631)) (node (lf 114912724082829) (lf 1008918473160163404) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 9529917454) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1006739465) (lf 3342701) (lf 1006739465) (lf 1006739465)) (node (lf 134702322573477) (lf 9150666011339979096094) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080987069898670280) (lf 950350790370050062) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144045712696983758) (lf 1310776) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 156136825323532) (lf 918841537642201128) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523358271) (lf 7527136372163099492404) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 950373883335802942) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 1044926379994841126) (lf 8523800679) (lf 8523800679))) (node (node (lf 31338833174565) (lf 1080971125838446656) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912860231) (lf 9371954895824997842998) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 9127264264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578824383) (lf 1044942878306795588) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 335881) (lf 3457353) (lf 335881) (lf 335881)) (node (lf 4228177935) (lf 7084360459103108497438) (lf 4228177935) (lf 4228177935)) (node (lf 100949364644900102929432590) (lf 9298167932724164952142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 738671706507608084) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 819747496795750440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729159) (lf 1062965520469164052) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 15973220462) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014031999119) (lf 98961684193332) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 9150503893848021368884) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 720652915320127496) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164312) (lf 12617859114) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728186064937) (lf 1080973874818842696) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877828) (lf 918839882737614912) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 1044931881915941000) (lf 1144027568137027662) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443753096) (lf 9150666030031676768320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642343) (lf 7674701295563557027852) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685160) (lf 7600923336363444011038) (lf 131954281685160) (lf 131954281685160)) (node (lf 5436465225) (lf 9298276037806919712880) (lf 5436465225) (lf 5436465225)) (node (lf 16175177933) (lf 1044916484390191124) (lf 16175177933) (lf 16175177933))) (node (node (lf 1237015) (lf 136352529055779) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 8855355982071061905448) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 11006533668) (lf 2023623) (lf 2023623)) (node (lf 68727329415253) (lf 103365099323428) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1466531) (lf 100061195821110) (lf 1466531) (lf 1466531)) (node (lf 106115557105825) (lf 9298276004821570879540) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457348696) (lf 792721504474628104) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816747) (lf 127555160834096) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 12685025421) (lf 139646433132579) (lf 12685025421) (lf 12685025421)) (node (lf 59928551710789) (lf 1117002666804412488) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 8781397854696597929998) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 253967) (lf 3514795) (lf 253967) (lf 253967)) (node (lf 29140480991253) (lf 8855364983772758523934) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 116009215295500) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 11007164452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825377289) (lf 1008913529518686238) (lf 3825377289) (lf 3825377289)) (node (lf 172631513350186) (lf 9298275998224501112872) (lf 172631513350186) (lf 172631513350186)) (node (lf 16711950553) (lf 127557509644344) (lf 16711950553) (lf 16711950553)) (node (lf 136905641205941) (lf 846770199574429734) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6912663591) (lf 927848738507571264) (lf 6912663591) (lf 6912663591)) (node (lf 97926681115941660810297348) (lf 8855355989767643299894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 7010528434717234380808) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 936853181466918968) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 11208302727) (lf 11208302727)) (node (lf 4228259879) (lf 6715371534432717832222) (lf 4228259879) (lf 4228259879)) (node (lf 130305886822541) (lf 1144026463994544204) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 8781587005880947834894) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435940873) (lf 3457393) (lf 5435940873) (lf 5435940873)) (node (lf 134702322458773) (lf 9372062969021915398174) (lf 134702322458773) (lf 134702322458773)) (node (lf 942163) (lf 1071972719321268238) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 1540256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 156136825323532) (lf 1008913530189774888) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592287) (lf 8855301945472603127860) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 14966833214) (lf 2056403) (lf 2056403)) (node (lf 17114800375) (lf 104464745218086) (lf 17114800375) (lf 17114800375))) (node (node (lf 26940786663433) (lf 1116999922857476160) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 9298276005921082507318) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 12617580552) (lf 7047258181) (lf 7047258181)) (node (lf 1148553160883421374) (lf 1071971073140834384) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 110512261111943) (lf 3342667) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567661961230) (lf 810734799982854174) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 131405666967695) (lf 1080987063388209236) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 90169885884436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 9297978760649094119464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974931) (lf 116009618112550) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 747687701855387684) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843072142) (lf 1080962877555081268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551833759) (lf 8265069185507607035956) (lf 140200551833759) (lf 140200551833759)) (node (lf 1024093) (lf 720654014831771656) (lf 1024093) (lf 1024093)) (node (lf 1121531563521933528) (lf 97868346441776) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 89464347826477860678582280) (lf 112155823800355) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 9298077853035035983936) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 81373255860236) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 130855843250256) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 123158389325908) (lf 15771984011) (lf 15771984011)) (node (lf 5302214667) (lf 9372062987713613070400) (lf 5302214667) (lf 5302214667)) (node (lf 62129454227529) (lf 130851279847436) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 9150449838557864919070) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 950336496316022792) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484301) (lf 1071960075340202004) (lf 16980484301) (lf 16980484301))) (node (node (lf 450583) (lf 878300893987373086) (lf 450583) (lf 450583)) (node (lf 4362543157) (lf 1008898681950863400) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 116011094556710) (lf 1777753) (lf 1777753)) (node (lf 66528306045013) (lf 1098968476816965668) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10773348921001831055364) (lf 1080963977066709046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115624206496) (lf 7527136373262611120182) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764496) (lf 1098966279136378888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065756268) (lf 855781789896474674) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 15906152589) (lf 1080987068958376032) (lf 15906152589) (lf 15906152589)) (node (lf 44535388872717) (lf 9298167929425630068808) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 93468018163726) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301854223) (lf 3342691) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864357) (lf 1008893184392724510) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 936825693877698572) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 11409817642) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1261056277933637652) (lf 1135014319085289502) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 139101174472885) (lf 7527091336166825705524) (lf 139101174472885) (lf 139101174472885)) (node (lf 761931) (lf 116011631607876) (lf 761931) (lf 761931)) (node (lf 1117027414004498612) (lf 8560081975002093977638) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 127004935774343) (lf 107215269298240) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840311429) (lf 1008906378532257846) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892547) (lf 846773496096096264) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 15838576696) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 13355835527) (lf 13355835527)) (node (lf 7449600049) (lf 7600815249972386922526) (lf 7449600049) (lf 7449600049)) (node (lf 8707854109071898132620) (lf 9150666036628746534988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742795) (lf 801728704534691860) (lf 7315742795) (lf 7315742795))) (node (node (lf 5436219405) (lf 3195253) (lf 5436219405) (lf 5436219405)) (node (lf 1098977826827436180) (lf 7527082322370501181480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 950356288330924052) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 13154648132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1288081174635470862) (lf 819754099167117364) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228309023) (lf 7527172400960118521908) (lf 4228309023) (lf 4228309023)) (node (lf 2056347) (lf 14161576004) (lf 2056347) (lf 2056347)) (node (lf 16577880247) (lf 96768432144426) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112241161) (lf 1144021520621748288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 7600959383852160712768) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 15973449838) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812293645844612) (lf 3457357) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 401449) (lf 9297969747952281223198) (lf 401449) (lf 401449)) (node (lf 8781650092566125297862) (lf 1117024657037197396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144652) (lf 6567833605142233874452) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 100617327796375) (lf 7600923341861002149928) (lf 100617327796375) (lf 100617327796375)) (node (lf 974871) (lf 116011631378500) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 6567806592340562624548) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15033704606) (lf 1135006070465789987) (lf 15033704606) (lf 15033704606)) (node (lf 139650796011678) (lf 1008905279020630068) (lf 139650796011678) (lf 139650796011678)) (node (lf 138553499295948) (lf 6567680476157833232392) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905708339416) (lf 1044931877552980016) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 97318121824393) (lf 1008918479804039244) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 9150512907644345892928) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 90169349013516) (lf 7047274535) (lf 7047274535)) (lf 3490073)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 11879669901) (lf 136347495596067) (lf 11879669901) (lf 11879669901)) (node (lf 15772262603) (lf 8265060189303468556360) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 9002677718788222386190) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 630797) (lf 3490139) (lf 630797) (lf 630797)) (node (lf 819754100241744018) (lf 8855337962174994251806) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510223437) (lf 116007603994632) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574799) (lf 7674728321559367811092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 1144006672785244200) (lf 8120639541) (lf 8120639541)) (node (lf 729173) (lf 950363986791481392) (lf 729173) (lf 729173)) (node (lf 112434676557187077582389300) (lf 104464611000356) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15369314469) (lf 1135007172595253302) (lf 15369314469) (lf 15369314469)) (node (lf 581699) (lf 8855301946572114755638) (lf 581699) (lf 581699)) (node (lf 1013431976446263456) (lf 8560027915313891016712) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1711436585663037532) (lf 12617924658) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280492531852) (lf 1144037463741677664) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344237589254090412032012) (lf 9298276015816687157320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 96766553096206) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394254614662) (lf 3342697) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995749) (lf 1144001175227105310) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855446076609906966728) (lf 1098994316951322636) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788374758) (lf 11812470832) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671579283) (lf 878301994170105896) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 12765696389844770111562) (lf 1540179) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523817079) (lf 846774597621006374) (lf 8523817079) (lf 8523817079))) (node (node (lf 8486322021408760414342) (lf 1008913531800387648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026930679425286276) (lf 1144014369366638646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 96766150443016) (lf 1925283) (lf 1925283)) (node (lf 14093884496544365527102) (lf 1044939579771912254) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 7449436199) (lf 9150341752166807830558) (lf 7449436199) (lf 7449436199)) (node (lf 61028197556295) (lf 1080977167783460942) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 1071944682177413140) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225023082331226124) (lf 3375481) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 34638441930803) (lf 9150395800859894513704) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632852) (lf 950363984912433172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 13959954512) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 105014166282395) (lf 918841538447507508) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 9298059832039456702516) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 1099008065611399276) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 936852087995236394) (lf 2039929) (lf 2039929))) (node (node (lf 31338833158153) (lf 109962102210632) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9150485886046581620800) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 720654015100207116) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 130854635290686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 925745) (lf 819741999237611550) (lf 925745) (lf 925745)) (node (lf 8781650092016033906830) (lf 1144050653250650196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639757) (lf 801722101290909716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704425477) (lf 3383707) (lf 5704425477) (lf 5704425477)) (node (lf 1107986125593821334) (lf 9150449844055423057960) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 134154579869812) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 7010555471708161441828) (lf 7852679219) (lf 7852679219))) (node (node (lf 15033958561) (lf 1144021519816441908) (lf 15033958561) (lf 15033958561)) (node (lf 1441187619047669808) (lf 1144013269855010868) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 7674485120582419595272) (lf 778271) (lf 778271)) (node (lf 8389615723) (lf 12617908272) (lf 8389615723) (lf 8389615723))) (node (node (lf 128104984289445) (lf 1144026468625399884) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668971721) (lf 1080969471202066496) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 7674638245168773726220) (lf 15638257831) (lf 15638257831)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p37703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f4350827d0706211c47f880711fa055427b87c0a2c71a8436f515f868e15f48af5161a1d6044c45881551023214c408515f914a22b447f88af107a23f4427832f0f7e09341c15151861a45428aec3630f79456e4728832a2b3158c29290eb026e455e454915591ca1fca8a9c7510e9a171a876d00f21d945463c190e6a29f13e43f788ff112143fe87f8846a1cf0d3487390eea137426c47e514d908e0dfa89ec57d0ac644f28a5c6b708ed45262c2836d02d6155c3e550fd8af2163445288ff02260d6c87e510da21a201a8a3c78f0f1a171a8a2c4d50f1a1c1a7bec2651ef9450e42790ad02ad450645788aca27f03b414f513d8a4a440c2c7513b81f615a40a45139829244de85387f0a12b044c84a8154a26b405409b51338aba400c45388f50ffa44ba898c11321b144be07d814880fb048c1e7851480f701ec002807ca25b15cc3d8512b84f60e0a858c633216144a640388ff108e0e0a893c57f015e0562892c4eb0b1d448e3068776a2430a4c7cf511f8e12445288ec7270e5e171a889c74f0b0a1c9439587872225446e2bf835b02a9446607d90b7899642da407c80f065a22bc4205117914e23d447991158f021e62889c7c922231abc35985c6a21f0c1c17551058afa4412886c8ff114942f62be90bca217161c1b49109824a05aa883c73d0eed44162c788a511fe42f640388fd217942fe2b790bea187147c26590c2906f214c41b51038702440645688af109d43fe47f90fd900e055287dc5310c7e1dda443d0c5110d43e645290f791fe23f287ac63f0df943ce0638146a1e315d434587b2a1df15f43a4834d0f7943b62be874906ca1ef285fc353217d43ae292858ea1d31ef4873c8fd11fe43964238380a1c71a843df50e18f0215fc08e829306ae0cb441f88f51012055285dc5812175437e13e8382a1bb0f2c20650db91ea23ca86cc57f068a055286bc8f71112137a86ac88d115e23e43cc50d3813e01a46b350d187da433e44390cd91ea218a444c8e51111432e265851909be189c80150c98afa1df484b87bd218f23cc862c8f51201430e26f81372183221c47a87f0a17f15f43be909711e623d44048901217b055427b87bca17714bc85250b98ad2132c384851f01f642de26f888911ca1ffc0a450b58bf21f22859c7990b1e220644088f2a1631d3c2c286290b8e1e3c35787c8a15f1c9439585c6a15b22bc40750ab8ea61dca854d02b0291429e47a87fca14b15cc2cd50a38a261dca850c05f01c1427e45688af11d14276403909b91fe211a84cc5850e9e1f2a84bc77d0f3142560a49093900e424647f87fa828305040b541978066065a847c3250a5604ea846c4252041182630486070a29422e33386bea1131d6c3e5508791d21fde45787f6a10b177432450838c0a1afa840c5310a290b260c782c8a0ff17fc0fc905ca08713fc2809042a0fb17e435f42c981da0b24825507b82ca0dc283cc75320ef14c43228774a0eb001405e485d91462172839c81d102541c6076803d020541be32c867891b71b2c46d48dd879e008246dc6550ce91f6e2ef864a8ef31f6c46d47718ee214043bc48bd91ba22f2836c36b0d7d41ae2dd86be8fa71f4c001416782ce02f2834c6d10c41419e33485588ff3237446247df8fbe1fe2832c55308ad1ebe3d785470f6d0f061d183c0a0c7016c28a50618bf2192a82fc5f90c91236646488d8a0bb01540de505b837206ec00785b30431231e3ed88c6903b23b440e50598312011c2f781a6a0af230433b48b78b4e1f6c45b5055874a015c23a860307a9209609383008fab1f5441250538746011c2f783bc88b70e8c02385ef077d115622d854508a910862108456a0a3237442c504f918a205646e8814a09b175c0178198a0971c041514d7f84ba35fa824c7e1188b23fc40340c58bf2191a061c0c3001e0312613c701058e1cda60dcc45183630842448c269837128424a8c1a988b129c24d848f188936e604a85589b5f1c042ef87329b5b36b46dc8daf049635f26dcc255049235ca6d6cdb91aea09846d65047811e198410c5045870a238c472884aa08716042ca87c90aa611da328c65114a62a8430d8a9ea083239c433c8d110cd19463288a5f0c322972328c61d0c3e2b1a327c6510b52193a6cfc1d1038a367a81fc5810a5e166a81ec581095a107423c50238b06408a81dc6670d8140e681a86bca06f40340b8840f82820082204c40f09fe102281ac6650cc61562313c8a70c4b23d444345a18c4e168431250338ad213740a39031911240be47287fea05b158c0a3858d20571ff4440c8f5114d10fe209843e8fbb1f7444050298a5a160425890210a8a165a813c583079610742558478a04b16042589023879611f2810c3cb0b0212c423c501f8b0212dc2b88596a03b1074228501b8e0a0a8a80ccda31b6a07546de46c58cce0862361c6c50b661b0a80bc13b202b201c47f87eea02715fc3c1815720231ef4807c80f115e241a806c11f027e05c2805c5df0c8d1a4618c83808cff19fc34885c68a6715fc29950098d021a4c2e3500785260baa802c52b062a1da2299c34b1ffd139626584e50a66137a801c5790a3215742c75001a0022e841838b50a0030c5c1868b3e9fff04740aa4ffd8af212a429285909ff7157c2bc849f1ff314942c5408b810e022c2ac4ff78302065a7fac03d0149) (ReplayFast.packedGroup 6 0x5aa0b6c58702d91f2e2c287ca8f9f16143e752938a5a4a4a95bc78721314ad61b591bea28b1d548a2507f831641fa80fc52d203d40362c3900ca5670ed422952b18f1e1e3435990b1223a1dc2957c09901c505c62c38170a55b0f3428a52ab80220422954c1171ff314942bc813b22ae3fe2953c41d08ad4a9631f876ea54746843b452a1806a01ca94fc36f0a8142d63ac90b4a53b1e1c844467b8cf6467a3dbc6850e621eda94dc5830796145294cc363230d3c3e15c82bb1e1d4a5e8d38808a52b104404c8456a1af1c7486b52938b0215c425b85989e5b15e41888f2ca52315bc88a485985061b7a3fcc7f910b11ff647a87fd251f15bc0a452838e3a4a0a86bc4cb0ade435a8bac58122e943361e2843f07d24334439528d8bc6192a86bc7990202435a945c7730eee1c9c8585289a19e0f9a875c57921d546f6295856f2379498e295832700da187c9315287811a050a942c8df100f23fc403918ca50715bc910458f8af2163a940c71321671e0485951db8226476a93fc52b064e01b430f813b210e1db293ec41d24f715c42568450a4f31cfc3be856f0e2a1da447088f391ea23cc3cc527791c21d9a0aac57f0226055293ac4a30dbd49ce1a1838287e70fcc03d52718a5201b480b526fa1360dfa936c78b0f12171a432c8e510c9137626580fb029240c426e5217a42e1dc2935d15702651fce3f988e510960e02402c853100949a62b480fb24cf44e4099515f8a4a457a932c573246d498e918813aa4c315cc8cd525f8e521cc488851bb8afa1e0c8dd48fd91fe15f447e87bca3e71604852430b861647ca8afc5630af21e0c8af858ea4bb427c3b6525b8ffe4554099525991fe23f486252578af243ac452925591fe23f4871c78321c5494e07d85630af242a47fc52518d161eba927c753249b1cb43b950e386ba15f487150c58f06457241fc749248e473c862883ea497158c924c78306be441688284eb09d24042923c78306b246028e9c57d0f061cfc3b691d311bd49162b691fb0fc623d43fe9194a4870c4c920c7430ed948fe45388f50ffa052a844c58706de422291ec87910c1473e3c1857d239d48ee26584dca47303e42b48719218548de2c081750b3548d62b4923381f6430a8dcc57f237148c627b876ca45f429c42448339016239441991eca45b0eac7f3522b878a0faa914c8790fc1472e2b691caa16f15a485b522786160a041c2522583120b4a911c7770bfa1452910c101216d487e3a78772914704040a447d78006228c3eb521d8ac645862bf9160a43717742e35219822604da90bc6e30f5d4856033813a9fff15fc1b28ffea42702640a3518d8afe46328a5c3cb2295484685387e2911b22bc44647eb90a61faa907d1550fc921e647f8878a4171cb43d8413d8afa1cfc9054133827a13ac099520d86c647b2905c6a10dbe1f04904d0f71195481e29c8148a40b04dc901d1551095480624985630af2104c8fd87e10fce23fc46888791156118c273858ca3ff13ac27482eea3fb132c28e81010e3215a426f51fb813e122406f51f98c3e149c03583c5091e0faa8fbc8b123eb21441c351f384ea0d241be48cf91a2233a851c50321453cee2ba868b0f593cb608b91589c5b3cb471682651e7547c62ba87aca3df09d41a88384a31f147c8c750199e6e07ac80c51ed83560bba8f5c4b3204547a6482882391a2208a8edc7810e7e476a8f2c345064a479217dc76905f623ca8f3c34523cb044c84ec381213a43628a1c3450afe09ec057914307051a4634891c123c7436c42451e18ade03e48b99137026d477e08991dd8f06476e1af90118afa4042817c56d013e1fcc8178146a3b315f43c183252375475e295856f099603ec38984df23ab46bc3b450e98afa43a28e9c8ff11fa473a8dec4cb01f646f28e8c7152165473e1ae87bca39b18641f551cb813e051a8e4c41d0ab122b61a188ad115e213c86f51878af215843be9186a38f04042b48719216d47161ae8ec885f723d447042f985f2144c17d51c3900622bc47c51c18f021c543cc5177a2ee1d9a808d01102a946fe3ad91938b0a464a8dec71309bd44262b79108a3771cfc1a390e8a37305548dbd09d070946d623780c2a367426c1c151b18af2462c45688af109e0c941a18380a213147438991188a8315242a09108a35f189447050b38af2148c2b090b2a35b0bac8d5c32d235320c48d3c8f5107d469626583ab09b520be47f882ea34723843b44f9785263e5a8d0d0f711bd224647f889109f1467e3aa87590b8d46768808384a337160425e852d0b2d21464298850a333241443fc8d110fd465e07d87132185465604f814aa3271e1c3e5519180d204ea8c7c0fb026d43b62bf836521d946361b08ffea00f1d0c1849006a317148c2b1858ea31315e43a1878306b2461e3de90f90b1d461618785790a46158c2c788ad115e213c8c1c34107014606149832ca2ff149c30c876ca2fb15f41b390e28b171484251858aa2f717fc325517980d2364a8bbc4f307d545d62b884bb0b2d42f631990bd0b8d45ce07c8148a2e313d409a516f80d204d28aec57d0e92457285ec67b0f161eb2848c77d06be052484890bca1db1df48768ffea2db1484252858ca2d723f447f87fb029143ae2b190eaa2d31e0c8af516785220bf2892c847109e23fc4578807115a44940aa516586a6)) (q (ReplayFast.packedGroup 6 0x4ece1e584c4a763013c10353af8a5a12f42cf53ad8ae240fa9d5c50f08fd4d7e04f935ea7531c2494853a7822e0c548c753a586de05aa9d1c5f90d8143461d5856521a248ea9d0c0b111ad47568ea84dea73f0d7c0aa43bd80820ef29cec57d022e1d243f689070f754d1e9a38904a73711848cc87baa733044c0588135272f455499a53958a2605aa993c4b3264d4e4e3208770a7230f14058939126694b3696684dea72321941f5517187da0fac26c9170a71f02bc06d538d8ace03f438e84dea71704943ad836f05f94e2627a813aa70f154c22c460b836a1d743055385807601d29c1c09908b14e063ad836f0fa14dfe221887710014df60268074a6f71df49b5c73f26d54de608981538162054a9bbc529075603ec47f52aba55601d29bac7090ee54dce43f880ca6e349b42ac536f8efa1eea9b6c31f026e13dc3b45189a312102a9b5c69f0f754da605380daa6cf00ec01a8454a6cb154c22b936388a201041df53618ae6165a9afc56d029d4d768fe935ba18204ca9acc41f0b8d4d5e3ab829b0e0d4d5629e87baa6a731147ff5351a69a171a9a7d14f02694d3621186b108ed49e62959278a69715c48cd5279863e49e29a4c6550b96188c33b889d11754d1e43f8464a68b1df49a1c73f0f75421e992908724814d0601b8074a67f46f44478805251d4cf600b8102a67700d422953398bbe402c99bc5b50e6503c609080f0a66b202c0a95333a64a421c80253318cda1b72997c783265b1cfc3de532b8d5a1f02994c3a908a911ce81a8473084d490618a9240a64f0f2c23c5325822e0c5409d5323878a118a990c03b077545de389861922ed4c7e13f80e0a17b049c85e531da15a056298dc52f0b2d4c6627f8596a62f044c4295315988a22942c7531381f648ea988c62709b51e8e3d18558a61f158c2c788a5188a214a986c7bb261713dc09a5309a1f2163a983d19908c110f61d5923b087a4c1643b888aa60706a4104530188ce46643df52ffa476189497ec8a70b194a262b283ab251248ea97dc4610db21f763ee88d2a5f3158c0a451cd878a473297bc11f00414bd639f92f38efa1ef2978c6730db94bbe02f813481e30a6407852ed883a11da975c0a7078a119a39dc5730b391cd639d85ad0e69468e28f87130ace137c861862509ee468a974c52f0b3d4b9e3c1835720214b962098462a5c7047c07850cfa19e0fa2970c60503814b7e40a8ff6a5bb1e1c3e652db8fae226296cc155215a241c35087c0a5af1d6c3e552d58ae614b42cb52d38bc20ef2968c6cb08c14b3e3218408a4634554449852b2462463a966d0c1026920960d98824a5934b243b352cb8e264012964c4f307cd4b1e4528590a58b14ac2c852c38d6e4b063c387c8a57f104c23042c5858a4aa60fa82fea443429c46d520d8ac64ae28a5c645229610328c5c6450ee146262878776a2db1a841b187c0a2b314c4322840b2297143c3ba511b8226446a892c5710b2d44663be917ca1ff17841dc50fd879610120a7d0a7029d432e18892a8a17b048401050958c5242f20a9c57b02a542462b49220a0b715bc848504d8af2456281bc57921fd40ce2bf9094a05b15a488c50138af244926cfc587206d23fe265903291eb15e481648ef8e924832476c52521f923962ae90ca91c7148c8c448db8ade45ca46bc35f20252346259914a919315e48b641978bb6065a461c56f212d22fe2bc918a80fb161c03e48b5831a416a459c5cb11b522be0e78d9e9143060482641578afe055a2c8c5790b210a5e0c38296875b0e741d643af873a0eba1d8c39d0761138626584e0832b06040ca419983020662231c57b08c5137e26584de89b7132c26d47bd8afa1ef2429c57f02a505662bf81588f7f15f43df47bb8afa1eea3e1c57d0f8511a62bd846888cf15ec23344618af61182232c57b08c9064e0c081929087214c421482d90a620b244ac8af11291fb645787ec8fd322bc3f44803915e200a434c8af10d1227e47788d690af23bc42b489d91de230a43bc8d110ed1f9e46887e690db2394436481f91ca207a449c8e511c520ae472882a90df23d443740e991ea03a2439c8f510e5211647f8892907b23fc41e482191fe20823ecc8450fb1226e42288be90bf211442f483b919220ea2d3c8ed0b4d1f4e47687d28b4f22cc2d34899916a169a29fc8a10a7d225e44e853e912b227c29f4893913214fa437c89b0a7d13e644b84f890db224c27c47ed912a13e220dc86d08351f66437841a81d31fb407440038fb2000a8eec73f23b94af62fb81b1830606c22c5c5790b154aee08e9126a57314942c6c5790b191f062be87c0a00b1d0c80250b58b0a42d20a0c587028144fe0c7913ea14b1614852505d83164172823c18d208d309e2f68c26a097063c825501b831e406a362c18d0d89069e0c481a687730e8c1dc43bf87460efa383c4d50e0d03c626b80f0837f062c0df41c1831607022cec5810b39166e2c0859a8b3316042cc45978b02165a0dec18b037906ee0c581ba8373062c0dc4427874e109a1ddc3a307750ef61d183bc88f3160c23c459f8b02167a1eac3a507a908660c6821888f7160c23d44778b0611da23ec58308f911fe2c1847e8fa316143e847c98b0a1f223e6c5850f990a8e0c782a2854b063c152429f831e0a7a150c18f054105be2c3816e82d3161c0b4416b8b0e) (q (ReplayFast.packedGroup 6 0x54de34b87b2aa6b1464a53482da3fa0404149882caa67229c8755531822e5312a97c46f098954b6044952b806a0292a94c41308c9549e11e9525848a548e0448218aa4347f431288e1111e1f7c080871926db14ac9b6551f81f23a6a471c56311c553fe34687b2906b53fc41a918ca9f303f4a7c551d84fe3e12a0cc5530f9946562b69194a18715a486152f7a3261e1c3aa87b128321eca968c12325ed10f624c841325a210f2a8dd50f16f554665e7871d167d545e1498357235653faa8ac7351d59544e3518c64a72b4e542cd91498a02140c8a447ed8fda1db29cac5490a8e0db49ca951186da1f2aa87c0f91cc5536e2b894daaa1b03ec731550b8c323b8a919c569022e48caa84c66d0f35541e33995058f021e6aa81c52b00d24c92a80c3ab1dad53fe08e94fea8bb03f4a2e4835a15a20d2a2fd45f02b14c162b283ab260953fe1ab9006a9fb225447c54fb88262ecaa7cc567218553de3c787d0a9eb147c94154f38476411c12254f190f21192a4fc5030b350bee38a82faa8971c543898b76a67b1a847ef476b86aa0d745e843dd800e4cf21edd49f026d04e626583db110a223c31288910fbe238409c83dd0ed544d6346823c89cb044c89a815489c301a47fc43db8996139427083db02721fbc3ef889111d6512a1edc3db07c6224446f876aa73301a49cc43ff920643121f8c3ff07e21452a77c5fd0bf61452981d30305dd53b628f852b0a4a31c2a75c5ed0e6d51ce2ef9472a9d33f647cf82b11e3952d6a5a858ca9cf161c2c28376a9cb045c09b54e3875648eaa70c73f0e862efaa2ec56728b94fe61d593f8a9bf12d42ce54dd850e091241bc8371211536e25d859ca9b314b42cd54d7a00a53568d090c4a48f2cfc3898b4085f70bec8e051a9822e0a4c1ac8749248e46a417552a38e864a8c86254d38ade052aa68cddf1ade034c71154cf879612cc20654cd89524ae247ac52311e940de1a5811d206e0e029c7c80d013e126c3f3938ea99718fc87d87710a1e1cbc20694c9a8a21012a63c30723c1528ea5188a6a98b03e482654c39052231c33b54c18efa0d7419654bf890a23b2a2bc0f928ad4d96930857309761a2c9b290f09c27027c1d58e12a03b1a2c80e5377813e4ddaa5ed40b0fdd52ee89c8134a1ab46f43be871321a952e61ad9032a96f1d4c87d54b591fa2292a59c783108952c64018840a95f0c9ca56c067026552ae2ba868b08a1043607d8e92820f04340048106905b223c41682bca953463ca3687f0a94f127c04f88f4a94b1fc4a51d0a722e552860339266a93f45544549002a93b2294a4dd0f7239d5266298863f0809517608b871d28b94ac63a787cb25621f3aa4bc3b30d0e1142a4ad0b10ee1524e2ff81c08c4f189c8de54918e7e4b661b392d8a91f4a4486d8808a91b001c03a548b86b63f0aa44c35d1f61521e29790aaa1e7044c28f80fb0ad243caa42c0c90dbd520e2099481908a1fea879d2cd09be22144478c45100a43cc42954358ae614bca1a547f86aa3ec2403c8070ff5217e1d6885f000551f608991dca8f7019c070516384fe458aa3cc08f004151de0378020a8eb1cb43b854738bba1ebaa38c36d256d51be45b80610005519e07d9466a8db429c89d546b81f61ff2a34c35b243942a685490eaa8cf0c548d1546581f6518e947902ba05643aaa30c0fb0ad20d5c819545fa6e6119aa2ec3072185516e2a28596a8b30cdc39683930de31bc43d75457860e04da90ac3272429515641787eea8a7013c95046f18de21dc2a28c03b0781513e1d38558a89b0a341c9544b87b21daaa24c2771b7d511e1d48452a88b22c43f580e0a8870d9c89354418166119aa1fc55d0b1950f635b8476a87744348015439988a4e7a46bc73f11ad50de80787c0a5cf044c3a492e6a86b1e1c3a792b70f920e2c90f87770f6650ce39587250bf25052a18c27f015e038294cc749253150be38e9114a85b0cfc893542b8ea6487c1b587770f961f3c39794298bf2451a8aec77d22b9509e0348619210d50963e587cf243e1ddc3c7878d284717e42ef85c6a8430d5c4528c452575507e13f8f7883df019c0f7541d8e7e473aa0dc06f00e2008231ec6310c7a171aa0cc5e50e6d505e2f294158cba171a44cc89910ba0eb2a09c75b0d765022a08c6450eed503e05880daa81b2294a05cc45223550261b591470f95501e0ed8f78a80b019c865540390be206a7c3cf8709b239f2a00c6bb0d72171a9f8c7c90f961a6c19f93f108cd4ffe43488f8a7fb040474d53fb81624c8a982c4db260a11129fcc565087e4c1426d53f789b646be8d78766a7eb211443853f38f0221129f8c8831022055a3f6c7ed11d14fbe3fd8c4510f24ede9db8852a7db214c40686a310fe119a9f5d1fb0d9a110a9f4c5eb0771210e196884311f54f9e0578e3ea7cb45042c753e3879611da9f0c53d08854f7e47c8685a2824ae233dc6850cf54f762098844a7b701041dd53d98aaa115a9ebc0410bd60efa9eac0b102ad4f4e1e292bea7a3157428c849707564bfa9e7c05503814f360598462a7974e1c3da501d895e407282bc5a720ad4f2632b8844a78f1d3c3bb528b8e9e4a2a9e2c78727871d3c3e453c181e64a3a9dfc467019a1b7a9dec74925e54eee31d85c6a2ef219444991768bdf17bc1e053b985a236bc16d53b789ea118a9dac3a922b1) (ReplayFast.packedGroup 6 0x577e29c9160a9ab14aca6a9240abbb017c07155db982e1ab45fb55d9809e01caaebc38521361f02adbc3790b0a161c1ba95b69a0b05f468255d58bfe06eaae7c1fb2b9d574e2008076aba30d5c54d55cf8bfe013c0df55cd90ca48aaae5c6050375572602a81b8ab8f195433b55b58bfe56d2ae2c04f0379570e02781b8ab83013cadfc5ff03795686ad08a6306c22bc2aded00f0f8556ee1ae8a62ab7302cc0578a56ab6f0d0c6a755b5837a00542e355b3868a44163c18561220956c61a2921cab5f0d6c1ae8a9aab5b07dcad5c04f2b5318140de41b1809606c2aa4c5d10da217d4aa48194ab4f17d431155a186b20d7c52746838d06171aacac8a5188a4c5aa1fc519287d3c6e302905c85d30ad478d42e785d213dc1735591804a3fdaac7c5d72a4655b68278676aa6b17d42e895492a4700ac7fb540f8d5a1efa9b8c9f513e20082982c0352b01497632e8698a10b398c75782b51d8d41d635a83d108ed3efe2ba93709f430ff42f0803b077d3d06244940e9e7f137c81891ca9e13146c9824ef98bba17943b74ef78a4255b2776c5210b21368e27384f5184f16348869126927b158c881858e9047464c3aa8339127a309c00f8823256a0a947cf493d831a062419c91930eb21e1c3e692b7127a368c77c959d0dd608f249ec93d1b4706340c4800b00320ce4143823d04761a5c052493d8672208c0c6818f0312062c49e8da31dee3c2412d8eec927b4ad449e8355031e208c7d14da39b46062c0c781cb1e7d368e0c6818f03163d026cec5e70bd61eba6cdcd9d03ba07440f48d9a9b3b36740f181cb1b45367692e8d9c9eb341d40524c278672464c3ac8755184e40247df4f419eb23d0412d8fa09f7f1ebc398833910464ad43828f9e9edb0b6c07682a4984f208c19c91930eaa1e1c3e692b7256a467c32e86670f661ebc2ba8c271f3e0a9400b800912e5309e6138f9e9e97001c00b81049e5f001400881049df31b8c842408d82ba023405e4d9f947218644f2482386721e1c41187b31b3e08841c94d9fa56a464c3aa875906721e1c41187b312de3d2c95b868d210a3db47df8f2f0f66367c7b482e51df2072c49e893f20113efe19c832b1f853d2e0c581bf002a40224b7c2870725208e41182910672464c3ac87550a1e14043c387cd256e15cc2ba8fbf12de066c0d181a507823d2c88894012b3a13142028c1b1fa13d2e411896f03360ce48c98759256e4ad400a81bf07260a2c10d959d1b3e54d47a58fa705c2548aa9ac32b1e5e3d6c172952383aa24fa7b6c22d072525be411829106721e1c3e691931eda19743d286932b1e56444b74f6d86720a4441191930f0e1f343d787311eda563c3338243007a0b427b6c3390f0e1f347b69307847a09143339522a5ef4bdc98389e7093a2762983c4a3092e27e297bca3713ca12345045225932246344964f6d90460ce43d7873105223efc3c387cd23260a1c1458f6d0486199c362801b233d3db695a91930eb206ec95b83392b3a208c3d787310aea0f042b987550a1e14043c387cd043e029400d8085280213142028c1b098a3db47a9825d1ca13efe2ba8019001606240c692250f4a25ce052824292df041416c48238672464c3aa873d256e4ad497b855b0ae6208c2d887370f5e1a341c982871f7e25cc4ab896b1276568c4b74fbf83120a44a74482390460ce47e148238672208c7b0c32b1ecd367e7df832b1ec12cde3f588b090470ce41c982110f0e1f348c98513050e087c10d828b0d8a003c003801b011e367c95b9193256a09cc97b85750ae6156c3c387cd0d361cf441182930aea15cc59b8a7d150254d453f4b3786b65652411c823166e29941ad93069047208c7858a7314e2568c5264823a31a0d5440688232b41569604f80e2ab470c4c81555a1815e09baacfc4ad0b2d54d60809534ab3b51cc32452f786724adc97b559b85263e6a97ed0a725f956661958eb6ab2f0aa475755959f620aa478f559383563d2292ec1d71dd540ae291861b24ba163a7ccc563205645ca785ca7505262a12783cb8305262f0a732cf071f323c2c15c8e649f330adc15a8e849e0f3e6473f82bb1e0d564600e801f233d563e005800d233d4f3e30293ceab1b148c2c7556faade163aac5c4652b1314dc2c654cf8c86533aac3c55f0b19561605d80b90041560e0209581810a0292abfc0692aad55ee04f90eb114e429cabd557d81120292abdc563029555e629284a500d216448ab9324aaef0d547e155758b6e16f436055738b561b02ab8d0eb2adf496445242ed89721a2c37e41838306061c176556d8ac21632ab5c709250b4a148025569901a21fc405857f01620f1443695678a76118aab2c14f1011558e9af8808aac314ac09b54278a56509aaafc53d08c1557680487b2aab744dc947470585421c1438187caa86f0d94a1b8ffea3431df43b491a10f75556600280a4aaaf027c24d80daaaab1a3c1205553884a0082983c09f1c21103e35683c508264c1c3e1412382d605bc0b68123081d55468cf87ceaa9f021406044e1894a13828d1c0fb23455536292858eaa9743145c955498c46551e44d881aaa8b190c37d55438aa61142aa0c08f0d8954fe22885531e7550eea1d92baa13f401484f90ea91cb03ec472553da18a2afa0b5c13f023e05aaa9dd40307594b8e09f92e2a18703e486155398aea)))) (q (q (ReplayFast.packedGroup 6 0x4afab83c52d079612c420348dd874a2372b82c49b01c55b2e38a96caae070c7c18a8b34ac87128413f9642888319b422057019106204442954c989620f2c29694c921b95bfe2f385dd08095bf64258384adf7412406f52ef81e64bba821c6b7096a537c8218596adf350043e456398afe58e2b7bc4ed10dd5bd688887c8ade71a8c72956f18eb61f22b1cc41301621224b1c885309da21bc40456efa3ba2d52b76c743061e1da2b75c5dd0c8d5ba616d85e52c155b9e3898798adcb0d9c97a56e38e8614ac423884b105e224c8aa82eb200a0acc09b56e18f0e53fab6fc487016e58fab6ec21104755b6e24380b702b24dccb1f56d9882621e442284ed257d5b5e1a2835f18195b5634485ed047d5b4e01f96709087210c88a56d1aca21c6463c56cf8b5e16dc32455ef8b8216f41d395eead9b16bc2db8646ad971c4c5bf4d9f8b6e0e942de83a71b3d5b261898b3aa3ab14748ea56c7810a5b1602680bcad870c0417c875705455b061438398ad7f0fe41fb820f0bdf011c2f7522d8c3248b2b5ec3bb0772414c01d85e1041d5aee37287c8ad7301a46cc56b780f63662b5acd9d07715ace18f83151681483e90780e0ad63010c0d34187830a061c19956af83360b6a7b6cf6d05a55ab604280bcad5703b415156a98eba1d5c80456a7a76201bc107569b8c325a6ab52c1b90376016430456a3a1ee45b204ac095043111160c4818d04751106220853708895a8630c8fecad3f083c10285ff20155a76193831515cd5a6e13f813ca10f019c30d9086ad33186c58254dd83365372969c3f725a55a5e1418b1e8bd317a40d356958cc20862b49c28b07315a46280850305f95a3e0268072ad1b0dac96b568b8b5616ec3995689864e3b1ab43c901239d5a1617882a4ad070a0c58b568185f20c0409082a2ac9f081cb27820eacff01041e0566d8b5a59b2b3ec75b0f9d13f627e85588b5b16b42dd8698acf714742938c2aacf31ab4b3bc0b32a510f3e1e7840ca9e3104c05994f0aceb1214ac356738cda0902b38c5ed034d59be18f832715b559b62f28732acd70c543a1889322b6401417596698e120a4416a566787a611fab32c7870f6559260d49648aa4b08f43c59524836706cc0105663816639429d8d3b1041d59860348baaacbf0a2c1c9565d86d60e4aa5ac35d296919f633e85c6acb757ac0cd93b1a76201d2b2cc35f265d4da602f9368a767102c9d98408acaf0f2cb115311892e0eac988858cacab11ec23f83cb0991594e193831f15b95946389871516f1593e02781c0ac9b127cac3564b83120b42b24c52b02761db402f860d0419591e18a831f1679591613e83430d460dfc36f88cf1099590e351963f0fba1b72aebc27d0e7e1a841a895d6ac831284351963f0fba4bc2b1fc6a32a5158f68f18382ac77001400380bca1bb14b425890dcac73104c058885326e6118a8dcc345237158de3cd93e18a724f82b1ac63d28ef14b425883cb080a103401d9476ac670d4c0aa526f868e49bcaff5631868a044c0aa9015211d58be29583250ed958b63158637228d58ae3a1873f17493f067e087150e262d2a7e0cb530e32300a7cec19b04093d8e7e08f6306563e72b14c3a509a61452b13c18f03160bfab12ce9b1f9213647ec5613868a584ab11c40d080e17841e05621809a00d403b561f89961594437561daa521f7436f561b8932186486856198f82527e8cc952892370b6c16887010549246648c891b004124d649a8937004143261a390c882db05b40b78549293d585e39f87830d3e4e6a97dc6730c32126420983c525f5432639f85650e264322b0ac52d09621662a71c56529c5584e1a08347151156d60c595b4aa930774aa455a38e86568a8d0c73f234153e638e94f8aa0f15aca835457822e515a90ac52b24294cce2959332a10f14ac84350d18a364342b08c33512dd45b63a4916c85d30ae417452418a564902992c52b264903a626880e88fb30e843ec441b8742106ab07c3372c1143be3be90eea8a707dca29559f8ae2567a9d2c52f243d4e3609293a491a3147c9c641978b0a23420c0c181032d4bfe28c855d25fd4e560b99394ac1b15cc98d55ff8f060d1c99642bf85220cc41088241057e08fa8cbc56f232d50d6a1a90baaaa71a7caaf87be8f9b0cb442091a7215a2404aff475988fa11ec1e995528b17162c25188ab119e1b823aac7590eaa451c88887cc88e715640488472ac170b6c16887010e654c7e034931eac131cb43d756078a4a147c50b5605ac0a25a4389897aac0b1c6438a8a2ca4f70e8c1d3927a9fe31c4c7f85603866a0e62b00c5710b3557be3c885589cdb399474882a91cd9367e35f847e9b37367c51b48af9b3657bc4578ef303b636a2affc35f0f7a57f627b9126abf70a34320820cabf30d7c9ea55f7895e52ae1d183a7295557d61d183a70aea1a2c22c55f3874e0e94a1e55f18d1a0cec3d755ef9b3636f478181c91e6d52661d183a5293148fe2ae923f287d528ea51920cabdb049418055eb83360a1c10755e9850e069aaf3c9ab075626daaf2c9ff13da0eac51a55e3864a5582944c19b05a5197e92e86990cbe1f2221ec3c50ada14a41d580fb24764a24442887908794bc625092f0a84b12cc87e53bb8c5e4eea816c51f2059198e2fc86630b8d1e7e297874f28491e5e3cb85390f3d578695c910d02ad) (ReplayFast.packedGroup 6 0x21e435684850f755fee23b847b07a602f278ac04f03e601e277ecefd1e2a07447774e679cce0acc78b57f98f0e44b2bfbc379064a4002bfac74905dd40ce07c9032ac130cecb0450fd895643f2998d027014e0a1499857f3a36657fa8fdc413091202cc232922923f55fc67568fbb056a3caabf7c4d50e714c7e253931eaeff1294bbf57ed868624f222fc4ed08be21babf5c75b0fa14d56233846509e64d529f5c413091202c42b6809f10a65c04404880d10e61f9c9f557e987c60eb2bcdd7ad22d95336bcd8bdb094e301a877c34d236643ba8fbc28523ee5332b18c0fb09c94b1e1a285232c6205548dc8c4501b24b1a886d18d221a5caabf3c5630b1d5f9609382fcafc703ec81957df86a65f7abf0d1131e7518e631c862d228d5f7e6228156af0721e46229782aef32034bbc887f09ce119abeec561257159ee0098019017958fe18b91e6ab13121cb1f54e38a4659ea335c51b29c502563358094827314a409c51718a5245c29dfc495277d3cfe2b48f3ea99714c4a6551778a3645daab4c48f2ad1103e241840ea98f045ca6354098eb65022966c51f2599433624190cc887b121c21e53aba7561f3a6d1c35f0162124cafc8da32b115f6e27987c2a22f158488b9724af93191420542c7858e1c0439c533181be0264998434b86960d4c5df572f811e5cbab80c0b12e0211929a9d3532f915f6634784589ddb1294776577d816e5df2bebc317060e2e8a343c6870df95f560348dd891e723cc42457d38c821dda47ec8fd108d57f662290f72bfa1f02be8c5ed0e715f3e3be830521cd17a612085e904755f3603a820caf971d443bb57c9914a4ae2be3c00d0b8d2c160348b04af8b18b43bb5157a2ae04d2be1c06916115f061d383a308b15efe3be879a9c7719041074de59bca034c71d57bdae621c7aaa9c7c109e6554abd1c0b72f454c7698e940ea06f0c3481b531d920e02dc98e57bba06a1afabdcc6ad0926562a477c31111dd599e20e9666af6f124405b86a32ef20562bdac5610aba31f2bd5c0672f555ece3df89072f6342b40aa57af8c7e1022bd6c685120d432e03690caaf570c4409d57a98bd61142bd3c367281d5e9600a801b074a02f423c57098c661dc2242c4852e115e8e1a78158a62b157c98a911aaf4309dc07051c18ac24702bcfc68f08ae115420f8095048609041449058a89f134ca27579d8d1e115aaeec0992bb95e6e25284a917b95e6630186c0af2f116422a841d098d5e562d785c10e6d5e4e2b09096af231a2c25c8450ac97063cb25578f89ae1354152578d8952124c5d9578b8c8610128e4c58323915e2642b88baaf0702c4bc15787864e40aabc2c05f2bd54cc620e84ab2f02115c34d9330af07054c27a8466af03107425593e2aeff01a40705589901a311443f88a52b12118aaa2c28d2a895df63e487cb0d360cfcbbc8156a76f311443c93b6aef71d6c1b587cea76f104c05893b6aef32034622887f114a562aa1ec41d095e50f2bbbc41d032d5086a10858ca35f46bc26f43d187a21452bbac7832c3d490e30d9242a3db1d0c18991ecaee71e1c878525f8f0e3cec92f87c8aee303ec26f5239822648e297cc0fb25f148e618f9238aed315a4bb4576f81f62d2abb6c00b003a040abb5d46917b55abe19d96ae87db0f9c27983ed025e1db2bb4c0fb29715d9e218961e8eab1d543e5575d863e0c9c56a56ebaeba0e02021c0430215402e85a96eb20161eb2bb1c4a32ec546e619291b8a027404c1c1576589fe11e2162c20d058a0812bb1c8a51dd949d630c9274a7cb4f9442757619b323abc0e48eb2aebf063c0c58302aebb21248539206aeb742942809192aeb303e42725757834608ea1e0cd9d07815d5619f91be9e771e1c79d5041a08245faba9c5470f955d461e2848307d147b608e836123d920ce08e836110664632ba7c35b09c95d3601e8104a7db12341e280b727d95d2e9479749a26e48623f6c52b062a1d0c3f657478a8e5c3aba2d10917f95d0e404911aab335664761461f8c32187c57e574186ae4582b9fc49717b1405e089901710a545862b09160ae7b104422b5297a52e0cbab9dc561281a5532b9cc04d00415cde1c19735a45e052a8dcc11323715cce22593daae63169c46a56fb85220cb2407d6fb02ad039e13d80e081cb0394073880eae4f0d14b9347dd8d461f72b97c05501795cb613e9129a252449a821d0430d6e12d42a2854708ee143c3e456378ce615bc04f84a102964f4e400880510ee23ecb1b50d989064f4a407c80f21b15cae2919724ae530c942725727a026437ab1ec7812c7a1e62b92c5610b1d1f7636f87dd08cd47d68fa88eaae470d3c0ab51c3a386052a9f7c0b108264fbc0a557218ada027c142814b245e0e1ab8fc80511055c761bc833d1d9d398607c8e6089b7126426d571b813e4dfc8ca5719890a4b92b4cc6192d315c5e30d861915e55c563f5888e89b715941d5861909b55c4e7018dbf018e38faa25d70d28962e12956c75d25591b9e37387c88bcf179c1dc44db8a4e136ab88c7872e1f0dc43e5570d854e512c38c8c72a7ef1cc439485c6a59314749fb5045863246ea470c52d0962165a26dc4db1116189443388e125911da68228768ae170a141c356d1891210fa850c3a900be5c1a812d02521ba029c85053fb8936104c9fd5651ada259445c5570989e6)) (q (ReplayFast.packedGroup 6 0x2ebc04f81450ff61ffc400888910ee19ac5d49021176615ec244841308861e5442240e789be2ee40b48b9f0e1253ec5e4852f0a3e03ec2cb848101ce0c843b88aeb0c1a19145d4806921a22ebc2568bb324564d6ea36886281cf14bc2cb848101f6631c5e698cb175201a4099935b0fea2ebc3f384ad176602cc07358cb8a5e165c80f84b1175e2ecc20998c98afa15a4265913b0f065202c63c74f0ede49a403480671752191457554fb89be2ee40b48b9f0a3e03ec2b487090e260c945e5913b24d246ec3ff805f00d22f344448ba90f0e48ec296901f0f5a0ea42cb8baf0cda5c1c24094fb2e3505a63848173318e40fc5e487130e322f2c59e91f3066e140c3d8855702d1631e0b987090a9215cc0b48bcb0e26428c5e444df9782137cc62d2531771630e3fd90a721ee229c3de84e90b1d6306804960889bf137c2528ba8b17f0d4c0a587fb188a43dcc5ed12709ee4bcac5dc3d70756126c6f993db1da54fe6293871327f1137e24f978d204e2eba218c62509be48ec3848430b173026404f8baf0d2e09029f7c09f09124fbac5bd3b70ff562d604f98b3a236424ca69466586a24bca213c665084d5bf68aa96fcb1631fa442756f98a621d3c90f87770e5e1c9c31c96f8b15f17843b758ad8b5217e439c876eaeeb14c494d53cb8ad20d14bf1532b86ba4caa218d0a707524a3c0a38bcb01323dccc158baf179a10c4bba4f738aea1a5c9e54f438a621032788cf111e8607147b958ab8896560ac54c46f0d8556ee1ad95ba859f17b416758a78e9e5d4c81f57e9831e062c17c4f6b8b9e5fa21fac50b09fe144428294ef04060fd43254f519ed609747a84f539ea609ac72858a59fae3d9c12f8f4cb1470c9c7b858a18efa46cc996526ba4d6163a8eac719063e4752881d10321d5627e0638134a6db03e438a936c810f021c0525651b12e5942c4ec4d505451f7605987dcb13709fc60758998e3a312ac4ad89714e95946c4a8a76ac0b5814b28409181220302c4bd897159a1c7455d58978e2a1c6455e4df19be2031c6c758958e2629bac49cfc1182a300438e8b50aca328944ba871d148d323eb288c8f17121c7463b57998a2a40d4bcc509d86a61df487484f7213942061e2857b0a52132c07d8569259a04d438487ef0fea2244433873d245618343b74535822e515c07c87ef0fe22244853853502913eae32586490ea64202787cfad1e3a071c7a64e899d123c3c7d558918b0a0dac3ad85150a9e1f2ac47c6b127c5517e1e2848f0162517a451c569114541ce01281b120e63fdab7ac5d72a454d1e35680b3268e1eeab5dc527091e21948aa922b0ec646423dbc5732d7519ee3c385732ff21ecc3db87290cf65bd295fc87921ee4afc27987bab11b1d4c17e51878a4a461ac45c3631f610c4e1898832b113127495c5887820e3a6ac42c31522fd620ea69832f2dbb0264b6e55878a5e15cc19b960f0e5a61342fd48819102561aa31c0f928c562068a090eab0ff15bc819587d8672597ac3dc31f01f23a4ac3ccd4d2d4a3d3ac3bc781065961d67d883891ef10c161828380b0e71a34b0457a986a21df42b085252f52163c8c388a5114e22c43a3874521ee436c42887bf0f361e641c086a70ba60c5cb98d7310e4161c6844855702fe4e32c37c343300961b61bc986b82ea42ea3bcd29101e60a4438482d681cb1e041a290bf20b615bc3e6943901ca0accc1b86ff11e220a4bdf87790ba61c82b5dd6bb2c1961a61879182b0cf1df487355d7864a575ac32c10701f23a72c31d0e330c324244289850b0bf016c0de5221a4422122c2ec36f0f3d5aee3c3874f2d76444c3d6585b8a5e4f1ac2cc265065d615e94898558e124e92c29c19b042208fa9f2c5610a4a4f94c17585184fa49ca421c78110854c2629193092bfd57f635095fc8bf71ec43b887730bf649b209bc117062a04da873c30d21cd5ea639f832521d14d9625d868b0ae61ecc3d793650aa65ea2c27d0db2f7d6136397984b8bba1dc2c24c1a50d2a08fcc23c0a10146008244cc39d113161163a787ceb08717fc82e4b0580ce2c12c20c5e1077d60fe21a83e107590fde1fb83b89d6b3b241958eb48333413c0cc582d87fa60b2c1ec00f000e01dac1dc0cb1be160e675f8e29019237d2ae3c00f000e01ca750c6cd2b8d00be01780331d4160de37f8296b06b560c9828406b0673b3c76883891d7d5fae09297eb3063155c0b8582f861a460aa72c30d29c960b62f0864ca32314a48c856b780d25adac15c36d104560a6026954e827f04fc0b45827824a1d6c9c083010d7641729add35b0cd55666acc8ed0b04b609415a82af1f35609674982a91d0d608e78e8e9b055e3e7ac10cdcf07c63f22c0fc5310a5e1322c0ec011002e0302c0dd3cf0c0a030caba86c30d8242242d591468bd3001c2f4581981d6050ac0bc69f300517a604785e8b02b148c98758139ff6604659b80deb01f23e48a0943eb01b00e4c05c5e3034d1eae59d81ab15b51e8e3d587a2ad631c0415052fd8ad6027c97e94d2859f0b3cb585809811e0862c03c04d00ea001c06043eb89d613d41f5412d8a5213d409683eaaf8f0624be395e8b00b2294894c83d22ce0cb247ec77d06a644a41c184f711f9600e43c90f726a960062b397e2afff0da41ca4271835609c2b84c7510e9a171c8579708affb1adc9e24485a1ee) (q (ReplayFast.packedGroup 6 0x46cc3df58ef864a468ac76c1071cc54fae08993eaa19f15a429490cf2625103e3a48363081d441eab4860d220d63aeab48152b16f62dc8e54f438a5e12f431f90fb0ee2143c7a1516f8a5245ba9cbc36f2cf941260588113272e46420acc113015e41240ac58e98a5201a49c844f9899613e2b8ac48f022e0c34907545182ca030a7a1c4051e8617aca2853518a1e1d349a8501d81f601a433597152b491a1e05786869eeb424c8934f458aea407279ac7510c521dda789c7510e9a63a2780c7eb2aad3bc67788f751e8a07147894ef19e6a3c040e68ef09e6b071c0ec8f34b1d31bf4a0b86fab1cf44dc09a48ef822e23baa98c3072a6163962da875d31c70a8c17e52ab806e4aaa824d049263d63861af9032905b1c64184882ca843158ca1058df861a045ca544f6ba26e463a407c0271ed51a1e13f809f101d18d631a8686b1bb005400f81292c51636e1b58300b1b301a41e280b3091e03849148466b1af045cc6ac30d31a75bf48c858d18e9e14c431c8776b19f3d1c0ee8f3289d7214c45284eb0b1950a63a7984528521f2ac66c35b30fd632e82a8170a19b0eac86658c78c0642bac62c037021162c6ad298b106f958c628f963085db18fc17658b98a4a46ae08b97aa85cf46ac17341b98376572c30387ce824706ecae481b90b6e0014091544f8036007c0a1944ea7c712cc9f157fb893e5012bf1c067202d562e292806704ee124c05980e10fc21f9c43c88ab2b155e362b497e2aee315b49f7508180d242028f0c11323c15b8e27491aca41f01a48c8827b0166483a3f9c7f32321578e2a393c2aa671ab48fd54fbaff6030a969c44b25a552762ac878720710ef62f083bc8b431b4c3b283e503d616828bdc1f922f53b0626c8ed69d6b3ad4760546d869250661869102a60348bcc284385868609ec1c28849214e4c021c2c3250709500e0348325094e18641c293ab909621948aa935587d64642986c1172dc544ae1a1912aa6170c5ca6250138ac6404a980d13b189d4b564088909101a21fc058869f26a94b469cf900f22f949be29684b128b64f8a8c4c531231149ae298875328210ebe2ed83af24d3500c0c0525b80aa0302032c06528dd462e192926ea2970ce4a7f50d1a71a155c9c04f4180d2123c06d48d9a5a2145242dd4390fc250c242ac74f243e1e1c9e287250eee1ecc32e93ba8e3f0f1424784668b4b1ab4980439d8f061efa074c39d0bb20eb442a885b11b21c7c2d286ff01d21f4a6adc6cd0daa356a79fc78926ad2f36a4e958c97972e7c3354bc98e5a4e925e0c35324392ee619297ec976715a4bb84baf81f20c5c5d781450ffe429c8aa8849026603641c34baf81ae03541c3920302652ea607c925b02892e7e4478b3d900a44ea073c0e7205a2ee2575d41927552a0e07d851f1e7d266e04f93b70fc23d024ccc09d132f026c3e98855076126560bf8ece8ccb00d403a8431801e0292073c0e71506044c2188665132a2f042b1920d114a229c62290a710a6031c0a549958cca01a45d4805f0862039c5418995203e2eba4cac09f177203ec28f88ff029e0ea43fd9707276e2eca332c43101ce2a0c5dc81130ad203ec28f81350fde1fc48aa8c45214e18944548153029e472c91d920d176602645d783a9178210742b884ad08a510c60738a83022610c45dc80fb0a3e04d43f787f1188a429c42980cb029d10c608980d5019e214c40490a71772053e2b480fb028d039e3848bb901ce1204218805f00d2019c06a8ba915d6053c5e58713179214c48a5414f975212040a792d51781053e07d95330ad2053a218c0e709022ee428f80fb0ad210c45cf8665179626545e0857302e616724cad82b179a1204252849f2f1a2ea45d7841d27c61a6c0a4878306ba1fec3ff90f722aa4c2c3e146658902147c07d87090e262f243ca8bc1094a19945d48bcd0a62487a3cac52f02e6167a332c77d0902129424f978d2e4a2ea45d7841d114a22a49f190f722aa1a6c986443181ce12045dc851f01f615a4384843117961c4c5e4866517821294b928ba924d6229c190879515d62f343fec74f20ed199628f80fb274a2f343ca87f10cca04d23cac51f01f615a4853862521b6051491d97bf0132027c1d4866d08aa2eba332c4f712021992218c0e709022ee407d8569029249a48538325114e2f24b0690eb1781039e5dc80e7318a2f043ca8431173e1ff459e831724d11ff60738bb9318a2f043ca8431173e029c38487fd17961c4c5e4851f01f615a40a492690ff61ffc40090f722aa1f9c9d2813501c22f3427b837b25e5217e79793408ffb15cc4cb899b24d20c94190833b17922bac29787710c7617ea218c0a70e1205cc9ca8bcd0afa1ff45d4885f179642ec5e48719167a0cdc3d790470862036c0708273317110c628f80fb0ad210c43f1485f81f61c243898bc9207e1dc42b8860d21a22eba3fec17301f614b494984df175e2f2c04f80db0ffa1f8a3cad8c517822ee4384806900ce2ea4575852d10be2e7c26f8bcb0e261e5242fd8c517822ee407380a7227601a45d4806100ca017c28f80fb0ad21c244cc89950ff61ffc43c91551112462c91d84f502220ea42ec97071766118c209841710bd462e0338aeb00d22ea407d95e30f2b462c5e444df82e647ca0b4c56d013e5b42073c4df1772132c2b480fb01ce15142b985711796) (ReplayFast.packedGroup 6 0x28d20adc6ff02b61ef451a87831082457c50b47bd8ebe0e6c28f913b01f61ffc8539155114e5394875890d0f061ef2486ca3f13460494ca247bd8af644ec3fd85690996211420a90a710921ffc44490f7107a147c1a387bf030e1ef41c086a90e8a243237fc15b0ebe0e6c48589390f060d1c496851f0ad240b489d98c90ff61ffc8538415107a43dc4448849065a1efc1c086ff0d52243618b85d882b7056c49687810736210450b890d2f5228d2420c52f327a28d4873899082b7003400f81050f02159c28f84cb0b8216f43c987910af644ec07d87fb0ffe429c40290f7108a455445388fb08265394875879b0cda21040ad8a3f068e503a0adc781140e161c3c983a3074e134c297993b130e268c2b88451068e1efcaf784bb0d36056a503c73d0ea6268c1a387bc82b714bcca3993b02b6039c4d1869f1cbd2106491892f2b6e15c4a2743db87b6210450388a721d624bc4d7892c940f429c89d892c90830d14b1f8841140e4f2c90e8a16940f1d3c2c2852f31ba4f2c492ca2d249e25a2420d1311012436cc2b834522c244c440490a72276285a1edc139124a281c5048841227603ec2b490a707b6229c1b79003256e28f2420ca09140e04e44928a0b1082159c3a780fb07b604941b782fd05220d0cc3b4a0b900644ea504c13931be2492503c139124a26bec2a902c924b1d3c492852f328e64ec4c8830d2306212486d898930ae28b24c4d2b702c642ea492ca172c0e24945168787256e422419f8991061a24f2492ca172c0e1d3c9f2972513222294092993b21120dbc43c85310aae59f44f181710d36122c97543dba152264a09cc139135e28248eb8a0f07b6282c297874f32862494c9d8989061a460ca1d884887b70f6c49291d7141e04e44d7977f140e2834c9f91a38a5661a490194e4940f04e44d783252346281a1edc52b027226bc19283db141a5dfcba55139a27248621edc15123ae283c504858107b5475eb1987fb23ad65163a99946ac67282409c89af21ee58cc4928783068e57fc86287bd1416262439e852f327558ce62281392c6626babcac51f21ad2826504979521d564fe94e8988af2b229ca1dd0a723af44ec5034f17897652aa471c4bb0ae21a3c22843db8ae6258209cc139141a0f6c505979513121d0c18a91d7140d04e64718a090b0215cc09c8a0f13b74e544b0c787289d04e61ed8a0b11c6282429597951312045c18a85731e2e258419b8743003e1704152800d0afa0d64bbf84e5124a05cca6c8a07020a276c09c870905a9238ebca898907b6282ca1d88e3141d50eebca89893056208c492833f2876281abcac3db14165e545048563327e283495a8a0f179b1cfc5e6593faf2a28241ed8a0b2502281ac83c33529b95e5678b896107b6282c5039795141a0cdc95a8a0f28fa641c4925795aefe0f6c99f8a0aa09f1cfca4d4f17a09e281a736ce651cda0aac1578f16a09f413c506878107b6282c28e90d6a09f0f6c153979514161c64006801f0216040419c8e9887b70f6c4c4904f328a249495a8a0f327e258450398e18ad26382ca3c5810a5e58a2ca2c3db131264fc2e0801f06d20494151988cb2730da4092988cb01b0804c06504f87b62624503993f12c228342d785c10e72521c50485198a324a0a1edca0707b628242b4852f05ba64fc4b0851f28ba515c50687ef09be31144929939209e40ca1edd93f12c2281c28c80fd022e0c1c1ed593fb27e2494ca1d769140d64fe503800d0b82007cc9f82a5020a40b4c99c7093265650600f85c1054a003419b872d020a0b52c9fca070ad2003400a875306d264ec297853101f628244ed807500d212944648dd9114e131c8539459251e2832c9ec7533277161c0929628b2734ad48c68988aeff03ec5035563aac6449a827ca0f06ca26222a5c54f0a96145233ac6550bae19d48279590966f2cdcbbf59378d462feac9ac52b063e4782ba4d749028963a608998e88cfb1a2433e580f8a5e1dba163c5ed058d03a61c9839902ca5b12030c06101d150be2b0980f285d64ce19a82d4b2631fec8ca53bfa77e48aaba8cff50475359e0648d66aab30214aac954ea47b0f141d584132ea248f423150f98f064cb487c958cb25f229c85394d2b25b5c9427492f2b2571a3c37c592983b23cf2a49c2052926083ac93c27d236512163c18484b24b21fc86c592384f6635ac90c30d2951647e04f8f08b23b1284343591b861a479aaa9d20323214536142834d2aa64532b88c573246e1404b88500b8f0e402a46ec40d08120ed446e59198a5e493aaafc1071d254d561e2848d0d3e557c9a1517f80d21864253917f11ce23a443387f726a9645e07c856923a964560e38f769e7f1ca479f590b8d42642abdec6c31f2117665d993130bb25ef2c89c709176564461938dc6b21f03ec8b757ff866e5ffac86c52f2fa71d4cbe9590b86a26422236c46d0d8564263c191b2b15362a4773590782e65ffac82c35b1da1640e2aa8450b2030dac3ad98d10f95443e08b8293221d63fe3369382b1fb09ecad2485b894e216ac7dc52f2fa5554e87b88790d3e1254aa958f986f205d24cdc489133563de24386730efa5efc34f92bf11e15bde3be873f090e104c9bd869f2dee4e6ac7ac69f2c2e4d0aa7ed4fd2a0d585eb0b96f7adee24029ead2d527a963ce2b884ad0b3963c61928ec6a367))))) (q (q (q (ReplayFast.packedGroup 6 0x2034467887f09f21c7c4f28531296e49ac3bb8a37129e183424a885889f324bc089899331ba0d5c27c448582121d3c2c2806101ca04e495b93c5067e1a6c24289bf256a51c44c9892f31ba045c27cc53128be2792242c10901ca04e42428493278a1a6c7fd94f11149121609c8493278a12144d589b7287e229c853814f2aea0264afa44858272124c3c3874f0b0a4ad4a3898dd0a2e117cbbe892288bf1e1c2c28575289d042609c80611cb6117c24985250b22229487b90c52872242c08484f9090a003400f8da30b0e3994396833730e6650408290a305b639143b8875306d207d41804e65801a007c00a89a1327a14c4516810500ea3994712c0fb1b19368e49b892313331a5cb07490b89f2121409c845f092604240308e5b0f060e8c1cd801b002a15849248da3017e05dc48592b9114e429c86d833502964a3c948879b1c4a3b2c07d80f50ba602b44cc4da388be158409c810909f2124c2e0801f2572229c85390db1b460a9494792911ccf03ccc994da388be04e424980611cb613e41b48125311a0a442b092b9114a20f4a6044f988be039429281390926018472d89b70aba50fc6d188a5123e43dc86284f91305121622f81390926157c95c88a500c2121472d4e6580d227aa22fc0610272396c3de845f01ca01840848e671cca64f44c94e67937e003400f80150a62285c082807513ca03ec03483351b09399603081391cb624d62e0801f05ba0a9449a495983ea1dc249ac1390b7a006c2db801501661ab436380c1038224d222fc0610272003400d8015017e24bc05895f908be264c48b8a37296e01d48b089e4922f02c43c18958821304e407280611cb6245c0844959892a42a248bc7bd1cce124c00f85c10546492444b8e6512ba245cc9c89589ccb50bc7324e6792da236c3ff888911a2285a084c01f0b820a8c09c80611cb600342d78e6712da285c28f80fd021220fc85b89930e121d4c71790a30ee24aa40d34e67827201842498e6712f61ef4a514e678272124c03080e50f7a399ca51895c9ccf124c1d18e652572229c31290a70a4a399c0a78bb301f6472c04c870912be0ce47b94e678926528a732d4a312d1396e51f84930ac6483445390a7029203ec51a4e4589a60e942db85af21463eac3b84e4185263a1a717ce6d1cca0ab41588e669bd703ec4db44f9b27a14c44d3848b09f1362e452967489f3494c4db445f8e92044c1af87830af64e7c404881112121f0c22f960709f2285a656d0f709ee1f0a49ace411c8a0b847174897af5a43123dec5630ad2285a20bc1e503a63cf20a6c90510fe5102030c52f01ca04e4006801b00c237ac20b814d125a4e540b984df141e32b20a6c13900c203946f58417082610a4006801f020a16042bd801b099615940a68173014a03ec244809f239637b43fd8593108a1deca27414d882e1594265813900c2104c297857b001a007c00d801523e6053449a87810a7e20148ca414d827203940308deb082e003400f81050a5e47cc9ca8a0f0aca132c20984290af616f42d780fb0a7e225c40288890cd61ef434c814c930f1a7c1ac87490f85053607d85650a3e4c4c0a6843b1d511ef63de928f13d5105e09c80e500c237ac20b892d13ea05cc9d64417827201840728deb001a007c0828581074e134c00d85b7002a261c2b886ff203e40fc03a81730286513c498892101f6105c3c38069293a24e434f8d8a930f147c297892302e6137cc9e80fb13fa261ca63895f066a396a6f5c52f123e64f44c189b71bd626ac28f811701f60e8c84089d3251e40b43ff870922aa45bc09a97ab134e017c8ac8942a1031bfc4e384950a5e583425b9081134d37ae4db84cb01f615a4297993d1306007c2e082a5001a04142bd801b0852104c0528489013e472c6f587fb052621144ae971b0f0219b4b0489d280c3039409c8061226e15cc0a88581289e1dec2b683daa3af15941ed5137a26e104c2c092030226054429785810e9e475cc6e85472ef6165c34d84812e01480e00d801f02a2050c2698a0f2bde156c1ed51d78a5e16043a7968d31b910f651a8a45087a27b289bc9d30af6104cba187812c3e26da1edc1132c7101860a880e50272003400d801500c202c405f83db082e407c03a91d6882f1bfc2b8852f0b02134c00f801b028657bc3a798dd2aea5dea1edc00d003e006c00a89fd0226054c404946b26e101862b9879302a216043af81390af6003400f801b002a0f6c9b881130996147c0a9944f1012202c3bd856921e603ec853862522aa45cc4379313273204d420b802700c10f6e78b901f0226054c4059155226e0f6cc878a1ca26f583424085730b0244da8ebc9a722c301a46c051378226054c405915501620544a27877b0f0e42a451a990f13d942a64088909101a21fc34f835f2fb6119a72fc74f2e8d32b62bd8429082615b48ca809f014a1fec6568844941f1e0c3c08a4a941b15c422c4a09868e056a503c48f241d268ec9080e693131d3c4c49946924b278cc6f8984921b249408b830d121924964c89377130d2436006801f00360054a549371232a210689b91908f7b12f4a4c43db8dfe407c4f340e587b6039409c46ff8a5e45d20adc7830d3e1efa072c15b02a20d14898963f102224248f393cb243a0c340728a35142e1e0c2c0852f140e2494c6e40e5a3ce0c349e5875f01ca) (ReplayFast.packedGroup 6 0x1fb23fbc325124a18647da46a9944a1a96980913a89a31e042bd841329f90c8e4f38a41143a15a407d84d0837f01840558087037e29148ec8a40837f021c0308139037e2924c308a08837f021c05595d700c25b34006801513da186403a80691bb502ae0438061027206fc3fb857b001a006c00a8485014a02ac19189fb082615b4352809f232a291c3fd8781108a01d40348c94864702ac006801b090a029419186a50ada104c2bd809f232a1fec400898510ee28b41d581688d4b12142c086a4864712142c0832313fa1a962b98787289e4a744864323801a007c00d80150f0215bc895884921b61e6438993708157003400d8485014a238c05586a513fe1e0c1a395ff208a46ecbf9890112be0c8c13991a7128e614c19746a5890a46543fd880121ee21dcaff95e502d11346192806924cd02ae006801b014a0f142bd83a30736005448789fb1492104c241856d013e46543c187fb10f22114b6c8463099e134465d8cb50d521a9403a80ab0baa019464a48e3890a19b44718481141e27ec2098cc18ada5c6a507c485141e104c006801b090a02942bd868d0ada3304525809f232a26143fd4cc1abfe240465bd0a72329283e8ec89fe91c719b4242868d141e238c006801b014a32dc4fd48e3941e003400d80a511c632de2b684130af6123c8ca809f0ff632dc42248e3870a27f4aff856f218e5efa3fbc1bf010e018409c83a3074e27a43fb89ed2bfe2404853919511c627623fbc57b001a006c24289d9014a104c2b69195013e4fbc3fd8921130a1fdc4f549858f02330442247f7a53a24920dfc08700c204e40df89e513d222fc4528c45130a1fdc490498593ca27a42b1930913da22fc458885130d226143ad929d024a0dbc4f5878130dd06fe09c8087037e122c29085911162214489541bf80c228e409c8087016644ac423884b10f243dc432871f2bfe47e451f894f0d3616f400d85b7002a0864060827b228624bc0df8289038238cc12f8e2c9ae7120c20983c527992516336937e927f220c40887f7816e5c8a27cd29d147904260398406810f01844e78087137e148c09c84930212250c2b1858d11621fac27c4087927e01844e78d7313a615cc3c380870fed24fe03089cf0272275c4a287831ae6274c930893e997b14ac19397e291d31cfc3c18523296906fe1b797ea821301840df8945021235dc2b987870fef25144e38061139e35e42c2944f2112260c92088e90fee32f26bcc00d003618644d3901f1356029404f800d003e26dc08280fb1bdd35de4e789d31ae744244db4d718f32436c93b410980c2273c4df8139037e271c24a8563128a04244df85230272271c24a85630b1a22a48aa8cbda74e26da4a2c139138e125403089cf13ae1e0c34f9343120e45044a292c5137d251609c8061139e271c4eb869f0f064d0c4818865120a21fc4678945134e24042de85b70d7a15ec006801b203e26ac0528413013e15b465e886e928b12542938619078a4efa0dfc061027206fc4e789d70e7e1e0c4a289bf0926148c2b194b4928b1e0c42c893f934e12144d5856d082615ec4db95e709964fd40b4485987460e9449f41bf80c204e41d183a5037e26fc043848510b224fe29684bd2f1521664d5809f0912274c4e789a727f226da242c3a3074e238a043cf17135649844d38585074e1e1c26985730ab204e4006801b002a021c04f8075018201a4204c0b31ac906fe2b18139092601844e783a3074a4ae40df88a51152017c03488791126269c321840b0812140425c89b71356104c24289d325960422242c7870f921a6c0598464837f04e42498061139e4ae44549155264a04264c185890036005406088ed123e0dbc092817f02dd03961b79089024a60c2030c139001a16f400d801501ca04243a78485037e124c03089d30ac24ae445887eb10b2086406080b311da247c48580e104e624fc935836f00ea36b249fd2b911621fac48580e104fe271c2db8015038224fa485c069121614c44d3493f8c824ae445887eb001a0054070827321f65f32485c3a3074a017c03497c9134d216609c8493257222c43f5894309f3019c152c0b32f4101860308109037e13e442c82a50e9e003400a80750272124c2de85b712160704afd84c70d821f3c7e8838b1dbd242e3a785c1003e0dacbbd82fd2aea0a8ca2682c327250a963a7800d002a01d409c801b128a03042db8015037a16f400d82190b82007cc6d82a5016635cc6bc8d711aee0b8412f958b127d2166006801509f201d40848139037e124c3a785bd003616dc2d7850310b21ddc485864b0dd2086406081bd128a369c6bf8db0928b01a40338944921704243a788590a061ddc2de85b70c821b0227cc1090e9e1614298962909f2216600f80152ef61f3c1b6812889f304243a790fb2ae90b962989410837f04243a7806101ca04e400685c1003e00544df84f906da54442ab8859054a242c29881bf282201ca0dfc53113260e8c1d285b7002a102c322894f037e019c6d58dd305ca3702485c06102121d3c07289bf027213e41b695110aae21644c9800d0036005403a89e500d2030405983551af9216600d8015024a03040b844f98e9e161400685b7002a24bc058811310a6202c8aa84f90d365dec3e7899331ba0cfc28b853103825eac03a89e502b2253cafd8a3689f324bc08980b110a6)) (q (ReplayFast.packedGroup 6 0x1e048e092910e261e6c4b4866d066a534c04c94dd0c92102430d8fd2887b158c8978a2c88132554940894c880f161425f41bf8f064daa055c109010e04e405f81bf126202acc158409148902ae08480ab017d06fe291924b2fce29144528c45231a039c95a80ab948602ac85940bf8b16042405f8087027200342de801f0b6e06fc5218627143a041435e8a4501f61ab475541bfa212287205fc139010e02fc08485bd0b6e06fc35e8a350e7e1a7c8ef8ee702e624b20dfc1bf010e02fc3138a2c837f04e405f83a3074e1e4c2b781bf080e202485390db0aba534ca83866d013228344fa4407810e4e544969379027106fe3c0856f0af628d49bd96f7120227d42b884f0817f4424006801f020a042404381bf01f604e400d8015080e4e5449b80bf01623882203c1390b7a16dc35e8a4b0d3e3aaa0dfc00d003e0414084808700c204e42de85b70c4e1af40df843d0a5a407c26f8407124510f6b6680fb1d4e3aac30c869f13d906fe31385690826121c0df84d10879189e2b9858113b513462b985810a5a137ca2784d10ef6475a308c77b07b5162e2de8109146e021c09c800d003e16dc313858b0d7a28fc39f869f020a285c07d991712da0cdc74b44f18ade0e8c1d390a721b6052cc7f879a837f15ec3c198f4821304240df83a3001a0e9c00f801509e227dc3088a3d0aea5e4403a89e500d204147128a1689e306fc0848087027215ec006801b0852104c2b6809f0912029434c84f1147a162c51f8a170f06132ca40814e89e3122404f856d082615ec3c094d32e361fec3ff866d2db221148aa869b09e20a2c37b92150c86253a34cc00d002a01d426089e500d235aa313ca3d0c23442450b458bb056208c95a892f067e264c18a9631142d10262b184088abb436c853814901f654145164485866a34fa0dfc109010e018409c84850ac6148c249858d115245544538625214e229462283a3074e528c9bc81bf0b1615748de92fd29a627d404c97d88b17162c4bf8a35322657c20dfc5630a4616344549155114e429c0df85750b1627fc51a809f029d162e006801f00360054c1592b5125a4e9c48c41bf8ac6528c291858d114e189485385bd003606fc2ae857729a6026410c828b066a55522aeca4b126e25ec1b6833505165844b2e8955280a2682268c961127112fec158960890b158c09c8409892623a20dfd605037d0426084800d002a01d4242801b014a12fc043813909a215740b980bf124201a404f84088abb003400a8075003e04142ae90d313c5157607d809f1bd1134649189d902e65ae225fc581027205440848485097e513c2ad857327de157225fc77b09a21e1c25f855d93fa44244fa44d1880e12fe8eb89e300d2266a203d47d13fd0c8e8eb93fb13c506fe5d9917312d102ae50e87131485021e0df80ab010e0c8c20384bf080e134227cc7131ae113462688109142d134619294a92212045c4d09261132512fe45f88a71162429c428986922762642203d1b1080e042450b93cb221213e44974109874600341d280150211101e1d1800d074a005420381098a5a216425e8108880f476451f4323837e02ac0438323080e134425f8a3689a314b425f84d1279647644988a450eb664ea268c0e7022e268a25fc325227648bcb854407864606fc055808700c204e400685bd003616bc50e8a17050a12548c58a35080e27d42b6809f097e5cdc516833f068246fc4c844078a5a0e8c1d383a50ae212dc2298405080e1144b67820304723dea25fc56f0f2610a404f867309a2029434c8cba864706fc8d88086837f01840df8a39226628920dfc0ab0a5a018409c8087144a147c0df9261148244ec07d93cb0ff61ffc49990f722aa53944ce993b0eb6282452441bf80c202ac09c8a25148e159c3c084cb0af60e8c1d3913b0ff6201442288fb082627ec2b884b72a121142095c56f251e201447d9114815706fc055832325ee12fc043862729c60184b6681390af60e8c2c589e7146e28744fc83c5099650fc2ae93d107564c4445288a91fc61d84432889102560fa22c5c1bf01560c8c04386270272162c351806125ee12fcb6686110c3255d47f54611a5ee12fc4f289e313b250fc4528879027254a42de801b0b6e005410c86c106865b7c7a88fdb12420dbc0e0458ba5ee12fc09c83a30b7a16dc35e8fef1fca1a7caf24323810e06fc19180ab0c4e15d43088a17143a278c30c83a3074e22fc2b188a7214e052c2c593828c23021c05581bf02721a944f2861113cd162e336827d0b151a961918087015606fc35486a5146d1aa62ba8139091648fc04c86972f81189e0308139147229045128611892222b4a1f4323837e018405596cd02720e6c19186271472243c4f497b5148e28942488ef70f0250bc4538975214e436c88a879b0e361c3c33786a90c3a184436589510b4e066c40981952aea3ca2354c3a31fce136494746278b8216bc0df806101561cccb6686271b3628f47f88a168c4f06fc09c806101560c8cb6684910c4e27ac30c84c71fd9189e09c8061010e02ac0df83230922538c2b088ad0b190c8e4f38a41146e290c50e848b0c4e50fa0dfc0610156021c09c81bf0fee0c8c35488e30c3227acc7789e291c70c944718a2d227648c43ff48e3864a63bc4f1848d2c891fde19186a90b025b342b98787289e42243fb47ed822e) (q (ReplayFast.packedGroup 6 0x33f42ff8ce503d2326c01c804f0042023c6774cfd99aa154467481c30342326c0f48ce5308633be12c8cc299ab070c66a81dd19ca610c0648cc2999b198490d4cc9800e08622a8c02b1a3a55040648cd0886f18140de832b801e1b120c8c2511a35025e26a84d3284500ae04b8247049235340c88d1a805300ac0148cd4836710dc6a94097812e34aa0c8c4d509ae5a1204bc32b012e064414882d10366093428385090496154417e8ccc8aa3340c125855119a1331e26a84d3282d154604b819105220b441c5854f02ca369c1c581650a8613ec6cf817a83670a44283850905fe091c1258cc6812f3444664824d012e33ba0d0c1f32b89025e0c4832b042202642a8854d09a6135c1258d171a3233f404b8ccf0c0a352c0d081b29a97330cae2812f193133f614885070a120bf42a78d4b19fa0e2c0b28da69a973c6c0f98ceb025e32a2699c16502f1346669d8ccb1e3607cc7164d17999a345c69d93cf1995333666693cf1a95345e66893cf1a2a33f2677c32b0522141c28482ff048e092c68b8cc79a32331c6778d15871641ea664cd151a1209341258d331992066c78d4d15848e3452165c4d50a0e13ec2f682cb1d131ddc39b4e6daf12188a021c4d7008539962fc8e649cd303ec5bc4e6589aa134c2ee94149cb719743604e5383ee5702722c03509a6135c04297389c67135cba64e2d99ba04bc65044fd89f613f2712c77d25a1385e35091b2870b0e145f84de986422b7a6ebc5a90b561afa6a9c4391aa537562388476984312942548c209b8b005400d80bc9b8305941c681749b7b146c8d24db5afbe22926d6cbbb231a2aea60fc4a10952307a3cbc7970f361c4c2b58c4688e3160c28284710ab10e161c28c5a9b53126c6ea4da786e25bc41ba42e99d120ba473482b71d3136965f083ab180524ce3b0817a8d0f24cc5c48b670d0e29d26d1c011002e02f26cfd1b50b2d366e2b8857324b93656076810487730ee49f498ae9b1750049e24d7f80d2375a6bec27b04fe271a6bcc08508de496a6bbc6ed2a5d35c62b490328bd302142f44d6b8316606a65dc49f25f932d64fe925e93b309fc4ec4937806624da09bc52b026d32562b797be984f14a49cc4bb38abe5fea1d7c033075d292628f9312948f27f4bf04a458baa60fa2edc5d720dd0ec62ed83b094871d3cc074a418a3e2eca51bc423311d283e01c8f1492ff0e9c4bf4a0d9b3e0182504d5f300c127fe93d806093fb57dc03049fb822e59aa4fcc2872cb527de05997b893d314acb9449e78a3a46ba4f2c57b2db1278e184930c93b70014b5349d9816659024d1c4872c392686a09977a933b02ccb214985ad7e5af24bfd7a500c125d6192975c92db15cca7f43b180660ec24b4d1990e3d2586849919492bf0b847d14951a91e46324a7d4e703820164831494d897243d24a3c563184d24e624f9812926f176ca9d8180926b175c7fb40ef858603bc825493396ce12845c441d79f0e3e4a0e9c4c32c02131a0e7c1cf03a640640f381e51b51074e0e78da51e6607a47a341cf83a6075c0e781d11b89075e0e98db503ae3dda0e9c1cd03aa074c6de4931926624c477e81cd03aa3c0a499c933319e07640f08f3692673bbc77581e71de524c60e281cb322924be38a9898924b3b6c21d8ed29247175cac8492184a60944729491995b62b4cab88ae2921f0494b61490d95322a443898a9691d3158caf048e38a4a158c87588a71162436c42888e3177a445438497ed30a20c9419080e717764e4c57348e38ac643ac45390a722e62ce445888510a4a5fb4c28832501ce61cc5dd453985260d5c08e83072066139429c96e2915b1fec45140ff8ad2027407f814690fb0d9c98e485983364ee23fbc5710ab11d862b9871b82ea167235ec31524691aa638991a08d4b003400a8075003602944d590d3134d18767f9861d1fd11a6643e890326a9189e3a181171121187626c8eaa8bb3017c06d458b8d5a4d122aec09f1c2d14de209857b2c3d148624a93d486cb0d943a495bd1ffd13ae186914c897f148486c88791b15117e2988404873709ec8fd432381664c7a09cc0fb1d49042630e922a817f236c4b440ab8ac6124c0588087aef25e0c27540618272018404380ab017e0c8c52081091266117c51c84913056292434f87830f26243c1cd85251ffa2294453887921ee18943dd84f30e8e1d142308537082a528c2ec8a2488bf04e403080ab0646290404380bf021224ccc158a490d3e16f42db86bd09be05cc29696cd13d20e8c00680151daa3b841f180751b29042605f808700c202ac1918a410272117c51c856309224ae492588a51492311495a810888bf02fc043806101560c8c52081390c4e292448b939e864702fc055808700c204e425f845f14921e0c9cf880d188a21fc452855d1472498478b832313f51576292920d2cea1204a5589fa88bf054422f8627080e27ec51c855b297d12fe0558061126602ac0308087017e12fc4ce84d186d261f225fc0610156021c05f982b126a292221ec28b2c05102685392f8821346344ce40bf80c202ac5238781010e003400f8a25020a147c07d90d712ea0cd474d40ab8272021c05f85230ac602ac248858d114a229c62290f7214e06fc08492f9146a60ac95a9224821302fc2b18139010e042429180ab0922163445390db214e01842db85af087a) (ReplayFast.packedGroup 6 0x327c7b8497781f22b3429c8bce8f9f0decbbd81a104d61e1c2a3903f0b36041c39a85010a2e1f3c19f8977063e0c1c5e7497781f21394c4b8e90915b068413580f9044e1e1c2a38c0b153205d481f8c15113314ac18f974e83430dec13582270f0e226419e93970f0e1e341508ba32fae068244cd39504d60dec7cc836d0f0e611444c47c5824a0bf2331cc6d176a545c559437b878e1e1c1bd826b12ee31cc3c38a3b147a1f143e3878d0aae147c45188ad205a1ffc622870922aa446ca2b8ac3178a04940b887712d02198c31d8f1a92ef1e1c1e3837b04d62266644852b238e31ca386c56d13ca1fec8b94415816609fc71c437b820e0dec13580f90f8a1f1c113878d0f0e151c20a8899207e166c20491490e1922662a387870f1a09ac3e387c506f6105408380f9044e22644e889d30f3e102244cc5950f8a1f1c3c393950e1a22645168a290f3d22669ca87870b0a147c451902d0ffe1c244329155290e290ca2b98dd133e183431c8bab2cc245c2386c0f90d361e1c3bd870d1132407c258897718c62af4c5b8c4c92ef15a428f91c7114631b462c89e50ff522666189521187d1c36294870d157a471c566470d81f2044ca5e916e882b041c07c85970a5a14bc39a8e8d1d460c7c18382b7187e2f3c73580692d02283c6ec437b878e1e1c2a3848106f6105438685970a5a12542478c3a88131cd4204470d8f0e1254642441586f60f1c3c384150e1a321238bc31f2ac11c363c38a3b147a089c605826b18e6147ca908c8911461ffc8aa9457178a64042538c36882b120413580f9044e1e1c2a385970a5e041c39a84ff0a2e14b4204848101f21e1c2a99395082a11e4053870d1592129c551470d8226214c404880b214e45540a280d50269105663584a718510dee1e3826b01f21f1c11387870d6e0dec5fc8c67272a2acc06180af020e0d6c70d437b891e0dea204c33d31263a621bdc481078e09ac113840909120dea204c41509021e1c2a3939523364c6c2048c3f247230c21bdca090f1a1e1c2a98547147631541bd8c36882b1e1c2a38be12336302a204c7870a8e2b0c8cd848f15450f1e7cc826a86f7525c888426b844e1e1c2ab877b12ee2d4c4bd897906f609ac53b9395170a158c204812502e2029c674869b13422d7cc808b8f16d22dd4249920d114a229c43c89e5214e18942338465078e10545be80ff14822924386871711312da63c3822716a60dec1358a770812155c9ca8b85024a05c467489a116be154c0cb846f1716041c5be84a90271268634d80a70f0e25e44bd854700d23bb425288a5116221e43f5871f2aae036c5ba8b69013226842378695254d33a6bbd84098f0e2d041aa8408966f2cdc77644098f0e4e545c2897912f633a45c798d116be3bb4453840916f933a6b598fb099cb002403b4ca38ac612944764c9b86b605622a8c35b323909ae1ad826a86f71e1c1138b53067e0db453b826b8f0e5e345be42278f0e0de419e834304d6089c0bf8ec8844f1e1c1bd82270aa2450c53b455186f61e1c1138379067a0dbc5a08551061a3b122a8c26b06f205fa113c37b04d6089c9f2830d022e52a45bb422786f615441a1826b0f0e0de419e8b3b044e43aa135c78706f20cf413583251f5909ae2a8837b0f0e0de419e878f0ef609ac59f900106923e9c3e38fa9193e326a135c5510f0e0de419e8547207e63e42a3903f0a5e1d3c1a1854f0b0a3f0c651816302ca09aa4a7d86f21d5089e8808381044e0e0a2a8c3430f0e0de419e8fc30aa20de41b7817484d7253c7eb8e4b04d63d324a7c609129d33563a7852f274a333e2ef8776999b0aac74d4ccba51e52c4c3b43d58c060f52662c7150e3a2eea479c8f32e1532969e78f4c93d303e44f4437b8f0e0de419e83171f59089e3c7837b19463f5c1268259044e3d9a651c7c71f85326e7b883431f4e3b141be8dc1108e326c7214c9f849a09647ad98091c85326e41e98589933044c9f648b39e3659f2450d45709d2443a2a8c7872e390fde41e8846844f08640478e4a83cf097c19741dd89ae62720edc4ad083a4d8c95341b386a662f20d0c2931f29066608393fc8327175c0cc86768057175cab688a0805335040158d1d044e079c2a882a70342076c01481dd0326206c4638d6107ee356c2eb8273054e35746b195490caa06cc1eb958f1aae10a4b5e41e7854e06840ed802903ba064c40d889b118e15440158d1d044e0cd40f383f79ac635842eb86cd0caa06cc33b8d57085210e42f083f71ab1079e2a785070f9209cc37b8d5d1ac635842e885f50da222cc32a867720d22bf458c90c91659077668881db805634741118d40834306840e281cd1a1206840e6802b194634720d0c1a11a3506ce3668655087619da0d0c1c30aa200ac68e8c9b03420774c2185ff03ce327c0ec81db193234c40d980c9199d06ce7d082a70bae228436686551036231c33b843b03663544200807a993332646524c9f8386610c68682591989079e0c684d509a633320eec1a103ce07640ee8d2e83cf342c0f38d088343327c0d0802b1a3a332c1118ca0999700ac68e81e51947088c6964c9984b2326264fc5ff193e07940f48d2e993f17fc6658ca303ce327a665c02b1a3a00e426984d7031a013c010808f0446332c0158d1d0446154412c8d3a993715440158d1d031a134c26b8ce919aa)))) (q (q (ReplayFast.packedGroup 6 0x2d5c49783b70f0e5474429492f925e089a5abc51304d60d6c1138b57125f22b44974b57979e0682289c51312ef0d541ad8a648a27144c13583b712ee05dc59b8fb116ae5474b234b57971229d43438159203e2d724bbc977044d144e0d0856f16ae09ac1138fb1076e144c497c177072d144e59b8f8504fe24ba135c2270f1a09ac1c78389043a0a1c59f82a12b310b7ec3a8f1f05523e8a135c22704d60cfc1c682733066089a135c2270f1a144c1358221167e0b7a5abc35b06aa293c5d58a64967f1e343ad96812ef618140de8011024e638a497d653171109ae1358ece877f15bc8e1929084d7144c135878d02ee0efc1158b37125e2cfc17496ab29d12cfe3c38734925f3f540bb8b3703420264a6987ff11120edc4974b378a5e2d5a497c56f0f0e154c2a3897b10a61cd43398979203e193c59f892f0b2a11441d48a48925f27fc3c6878f0a8e165c22585f12aa2171c3028f0e877f09ac0bb8513076e06843c787870aa6151c59b859516ae24bc4bd88531faa19cc4bc8459203e41641218219001e001c1df85a9037a3c3a5abc5850e9e1e7c45698dc925f041c59b84810e6a0ba482c84591fb224bc5078c8e967f01ec59f4b378b2e115c28b852f0a5a01ec59b9283167f2c146e74b3790a625e433984a11f9925e65b3910916c5214e6478b3e8f9f0d6c7644513850e089a16fc2a110a509ae113851304d61d6c3e29397024a406c3e798db00221aec14381bc84d7041c113939506da0edc0d0878d05420b7c3c682a1272a0db43c787870aae154c2a3984504d6487c85187710a6205c42fc80a730121b042378c6b1ec625e413994e916ae2e0459b8b5a98d717e42ee82870c952d5e2a985470cda19cc14382430c9602642f094d308a220045ab87e7263d09ae150870904d61ce42f581710b5217942f698090d823d8c237845130462cfc339902d16c52cfe8168b7892f3178cbe342df850e0b7a429cfc31ec23e7a16fc2df10a63e7ca318f0690a755dc59f42df90a63f0c7d68f9f05be0c9c5694853863e3eb2289c227071e0874113836d0f1a05ac151959884d7144c39a826b0e710ede64f8c6b044e0edc4298979272a068407c88db0ffe22244688cbd2a622eea65ecf0717860d546654c9f98d6089c1db8853272a06843bd91d12a4214aca638bb698d7089c1db885312f20db40d0810718d62cfc1aa8b7b01f63a72635d10915b22ce262ac78d0f1e4444aa84ad9862a51fa4bcc227076e06843c6877b10a60a844bc8ad92eda236c3fd87ff107a2224468898d01f206340c58293230239c412d8e7295b3089c1458227076e0db4c22878d0d6e018488890b112f21acc4299395034215bc56c88db0ffe22244688bab15ce54c458b4ad9a72617b4b2749798e9e089c1db836d308a1e3435b806118aa444485888530d660a2c4bc95cb21f61dc403d8709039e40b456c4c55844e0edc1b698450d66214c0c5818912ae0a2c62a893b0c82593a62ac35506223c4261dc3151f590ede113878d076e0a840d0856f020e30ec62a98cd01f23904633d4f514fd315662a835b0aa62684145878d0f0e1dec0aa978d1012259485391a72162052c197809904221dc4b6a873898ab154c4d0878d122a29bc85890b90ee130ee3c385470e6a30ec62a8a6514de29d418a871301f63a4262acc55167e51845bd4c55a2122ce4886918d16ee202c8cd91552a062d6261dc78d05421e1c28c80f9326a14e45dd8cc52059146639a989701f23a14748831f1e150ede113836b2fd2089cbbd86b30aa626841b5875b0f1a1e1c88885190a06049c1bd8735076e06f4b404bb59efe392c1288f4c930b1c5438e8b1a92f72b648848ade876f089cbbd878d22220a34b168689033e1bf42f8820f130a0edc1fc80748a33154c4d08bb50a3225ecc6681a092f72ed40d0854712f6466c61d976916f530ee884835b243a2dda4bdc22706d61d6c3c698e30eb6089c1b5878d2d025dec88886b3002200240de897b051a067c9d84c29815e32f228cc1a10a322f3e53a910914dd2ed6113977b0f1a1acc1b5875b0f0e52dcc4690b120365a043b8801100120b1c0de828d2761146611381a10a320dac3ad871501f20c7c46d87ff1056459c15e4519844e5dec35b869b0342151c558851923362a8405988db2e3e1c7a5d5c0f90636528228cc1a11582146455d42e786aa06ac1734aeb9e320aac7864881893a2204a834409b06609347734227844e2bac2044b75836a0c025b4d46303412bae07c8787067a621a521c29301f2041c740440988122d348998b4a8813089c204874f0a5e2d2c51ed375205928ee1498ba0941f15bc8ca8673013e4f4a504c8db0ffe4554449936c88131e1c0d082271412041c07c840894132d448848b4a93430e940308dc50d6e11fa4cfd40d2e5525eeb1681bc92f3067cb274977850e0e5a456c78d0f0e521c66a873891330dac3cf47c586d61d6c3e24853aef61adc3e7c36b0eb6155c09287c502e2607480d4663863e03f438c8e90878f502c442437b999e42aa135c503199e428a0d0c3c7034209ac07c837b0f0e22b43318ac30a722f141b5984511323222331c7cf06f6068413580f90cc661141c598868cc75dec07c87870ef625dc295831f12f225ec08992190fde311442980a715d6054c331497b8f0e2a1c4168abc92f31e3c1c6838b1f52) (q (ReplayFast.packedGroup 6 0x3ba415d8e6285632cdc78c82b11f7538d6725824b1eca096471a424f849e3d3c1248f30849f091c1278f689da73b4c7ab8e3f04ba3cf2769ce4b1d97092c7b341e583ca3b2cae78ed31ef207147a44ed3838e64a20f2cf191e0a07940e68da12b9e3bd2768cecb1e323c140f28da09d973b2c6e381d91b7d3b2e0ef94069d4f0e941d3847700c13a9653f953114dd3a8e0898a41110a0e4c622942c9b7b15946de4e978df217e437e4e8d80160074082964a9d0b3dac0a74ac586b60d745624e838af6104ca594707aa821be22e1c55320ea49b214ec5c30eae008414e87069d030d741aa8bc69cef03e429c4e73a2a61dca738d571167139ae083950c9c830d7cbc64e1b8ea6428c1804d9f8cba1b8c83e4aebb04a2bac7374d8f8ea60c026b7c7092155358e38494869ac34d9c0394d5d81da63126a6c1dd1a99356e31490ae9ab35fc46abcd57056e0ae47374d579d260aec78c4d53a52e46326a8c5090a0e0bf26a6c0ef0ab1352e02098408f9b1e0c1af8e9d0f9a0aac7d84d31863e03e429597489a5f09cc06c80cd1bc92c6659591091631346e2d493369a33331419a8394928f044c29289469a2f15445884d0d81e659a2685c06914a5048e09183351d9d342625494451ff9340e25498111ff90b7e17c860505bd33f63ad81250602434478d816e999f0134ae380c0967f1b0c6eb94c8961f1a8c8fd498596ce240a1c4cf531fdd048e09183891d9d257e2ab85492a6d24ee2da906a85f712a424f8b0e85bf06ec0de875b2fc908761848f9682470a1c139839504520ce410e8ccf0246243c17d893b2b760b7a49dcb3f25ad0b7ec3a8f1f05be0adc15a8fe105923a7217dd9051499048e1ca898512762b4c56f82fb06aa05ac09198751e9e0a7c4af4985930a2bb417d816b053e56624c2c395130a2cbc1aa830930e9261639a89851dd1333e1438ed1198a333c3a9890f2b762cfc3e5490f82d604940b7890f31ca4172677c367166133a605f968c999f0d741aa8af0998b1d3c64ac0bf0f95195e34b85752f2d169605985a48867174c82b41b386a64bcc3a2874709de1df42be856f217e06ccc5f880921b621bc64a86570ba610cc82b496192c23ffa570cae114b624464888a4e993f1584a83849d27bd244e1a0918107ee0c12488c5610a4a045c4888a5f12264a6453149138a4a1d3c52c80fb25f240b43ff90a70e12455444488a70ee604d491d858d0a620f845294911822e15843c0891112261d0cb9590b3062a229445388a90e161c44826882f107a429c86d889322aa03d407b94d30f3649049928355065e0bbc0408659193d32f68d39876993f012c647c5f725b52b865708ae922662b9a570c3572e825e3458b497b8a663114423985085f71d7c17d897b15c10bee64782fb326a293a17dc3090ade1d0c29582fa991f298441a8aee98d703ec817918e92d7444c4b5477f8efe4f243cd4c67ab2a3fea5e7c52f2b3d2da61c18847109e43dc8a0992c96cf45544fd80f3026d2d6e13d835131412d5e853884922551fe630c84a70dbd00b62ea802d0ff219e23b6d73506f90c3e18791f50ed92cde15482ad1e55290e0838d9505a525e61a1835506b629ea4b5c5310e9e4a924abc507206a454a492d393051a3c4c3bb48d1a7761dc2456c4b525d10fa6294886522aa4e241f4482b809a11bc38a402d8baa00b41d647c58d964d2238ac08f018118e631c8dd91c4e033475d46398c72034406c8d6e8c73363c0678e228b633aec6c980d31be5146628c8ae5062a2bfa28cc30d064a2bb2289c6eb0dda1032278c5d103c63fda1f6c7250e0d0ede2ba845682cf14540298166857b24946f9426ba84e2a72113c0f91d590686816929116ee620447c40bf844e02fc0d0836b2fd1068605f82270342255c1aa826b12d643ac45390a725f22592135d395122a5e344b241a1817e5db40c485b1031e1e343c387391c5d02fe0d08b69017d068605f81a1319a089c1358107017e1e1c07c82bd272a22b4c4b9514857b02fc07c822704d60dac1db81a10ade155c1f694f5156e285c3e28125052205c48b980a70ffe200441587e7057a4c7c638990118550fb6a7a8c6e84d7041c05f826b044e0684278878d0542041c11381a10f0e4e5428c8c6707da290a278c4f1156e517454044f181f21e34150877b06da13c414994f5176d13c67418e7706aa2edc4688249110a20f4198440981e652e21f6c547207e0e2c59b42bd8e2a0c7c15e40bf844e1024289939504d6041c05f8b7701f609fc73e40bf844e0fb43a784090a260db413581a10ade1e3c2ab85530ef6151c29290eb1102229c85390db25f202fc0a591150f362d8c04c87090cda13c429886390edd13c622c845b047e6024851817087db10242898227272a06843c6878f0aa61dec2a3892f0ade14948758881114e22a44588979214e436c44988650fd613c40a4814b25f244543cd80f501322dec2e9870b0cda19bc22c8457075212045ab8b590c320fb25abc48112c6259c1d984ab0b8e2db413f809b0be602cc03280e0925f2e0c8848b768a27089c9ca83b7034215bc5c090eb114e429c7348148881309ac1db82270a2610244298a7288131024289485384fe3afc1c58f7e8813068419f82270f8e09ac2b7877b02aa202485391a721b6052c197879b01320844336840907160902289c26b0a26) (ReplayFast.packedGroup 6 0x44460e88e1188659140a68c4d060a31240b68be70ade5c2c42490db06ca164c3c0879b0ce227cc4f78481022230744708c43109a1f9c853860d06fe312c307856f050a1e040a494d3222a1e6c07b80f501361c2c337806525b602b4070437f829a31340b68be70706313c2b783650b2a1d3c88f876e82235c2c42687e7109645541428069070e464409980e307d2185c088811501ee265a1b2c305189205b45f3828506ca165c297852d189630741928619094e0e1a1b2c16d17ce054c552814d189a0e0c627854721122eb41868fb302da2f9c0a98aa5029a31341c18c4f0a8e42245d6830d06ca045c1828c492e16212c8aa9191183a151424a8c43204205941bf4365860a31242cf8edf0a5a129c60e416d860a31240a98aa5272a05cc627816d0f2a167c2ce8c4b0a5a152460e910b0c3253545d6416d860a31240a98aa5272a313c0b9836502da0da48718bad120620fc8ad8b6311de048cb01436582a62a940b9830518924e5462786a131510c160a98aa5060a0534626817317ce0e0c6279043188614d460e848f06ca09ec0598e3f1ca21bb49cb84ea8a6b0d940a98aa5060a0534626817317ce0e0c62790431886466c2a3908909d72f9c5d6830d0166391a1b2c153154a0c140a68c4d02e62f9c1c18c4f02ca0d9460e919b0a8e42245d6830d06ff0d247d84365860a054c5528165029a31340b98be70706313c82183d700d2601c1a18dd2860b4ebc60e96b700d2070c6cc866526423b5c1d88eaf051200e49be983882a7053462681531892044c1bf8be713ea27c471280af1936313c98b8c1d1012202c40690a7234e45543f388db16c60c14585921500ce312ca1896f9092a310a182c33503365844143833f0f02620a0a9c37f17ce053462689f513e2054c6219043096a313c1828c1d00d2476c625852f06ce61fc5b1828b066a0d94320892486cb2c2c03d82771b6d0c160a68c4d02a6310c8218c4f0efa49bc9cf869b10220d944848bad2dca52dc625415386fe2f9c089814d189a02c40a98c1d097a4c5c404880b214e455446d8b63066a532c1458c4b0a564854585864303361bf4af592ef2dd1054e05881130a5201a499a815318965aecc754153822614a4247806927221834058852f0eee1cf4ab49316829b27d44f8814d154a0dfc5f381531892498460e830518965834ac384b516c6310c26fc0f9184d0c160a68aa5060a51f46274153829a2a941828c4f02a63074034885a82a705345528113060a313c2b9852d11c24d84621848125aa054a0a6c305189e15cc0a68c4b0a5e137c5f38cc1175a0d3429a8c4909d60a1462198d711c2307229ac305189e0534625852f09be2f9c6608bad0e9258342be9261096a30746218529078a14d4c398b62829b0c146278ecd140e31249308c1d029a2f9c6608bad069a648a0a6cecd140e31249308c1d060a313c39f857302e61ceca6f848118860f1499586ad02993b361928315063e2f9c5d68b6302e65ffa503c305189e1cfc8bf8c1d0a5a137caeb8be6860b27d44f88305272a50d495a8aa518962eb494288350e122d8c19b97f8860b1e1c2b98be71d9a2a948448a07175a3124182830d022e460c5b1884b109a455446782852322307429688e126c2310c24086a30dba19b419d87b2940f1e1c8448bad022e60ac5f3830d208649846218a0718390c161a08ed906093bf680394550e2d3b661a08847109620bc8aa88a09d9b0dfc62388fd13d3492c62748fd86fe311c47e8c49069e09f4809448b93ea27c49e297fd12d61a6c6218c1d016e122cbbc48fd86fe311c4fa89f1258e14946259131188a2294b928c4d12d630741bf8c47258e312c08993c52ffa1a6c62180b709165de4bd1437f93ea0dfc62491e5189627c447e8c4f0f6e3134297856f068640cc9458b6291fb0dfc4f789f306a623f4626897b82aa403c0d948fda3ca312c297815106f249921bfc8fd06fe313a47ec9e9198223f4626437f92f62eb41bf8ecd189927a69738bac86ff27d44f891bf0f0e0cfc1bf8c490f6e312c4f4896d06762d8a1bfd131188a211c13e91b9189664645b1831706fd3b361a7811330fe2d8c766972d18913b364fa89f123ca312c730c52f251533068ec8c4b32322d8c08380f9062e3a4a47ec27d11f90e0e3be90e7175a0d4413d8b5b23660e0c625869b0d421ab44238c49188643dcc86926f25e62c2c60e84f70642634a1c3c06927560e1a507ca0f189e4a4c2b894db083a2f3c2568c3318f631fc2cc861909fe40f403484a71b263b649be8fa12675283e6408cc118fe22b49748c7b0902283a660cc811cc23304a6f8ecc9cc332047308ecdac6e31ea730c41318ca4ebc25a8c3309361d7c6408ecd1dfa0cd47304cc18ae2313c6408cc11e1631fa660c8ad25d231ec240867319813c2e2b88c4f19023bf47814e618e6a2dfc0838e609e0715bc88a88f91006465277ed6cb066a3b3c0b998b5157d3bde2468327208201b229dc3352a4d04269cd853b273901b6294806d021106fe0df84132c2d3bce35192fa88e315c48e4409180ae14142ac847101210ec693483b09ddf00fcc054eed9b9e3c740f18fd29dd742bc3d74ee1862e37a276dc30d22793b5618b830715c924c60f289309bd325d46f48b5085630ac47cd8f0d056e3e92666c31516712cde6668f9e85773abc76196b1227e))) (q (ReplayFast.packedGroup 6 0x3dc07a85d30cde0a54109872111aa169c3e985f3035e1d2c02483c9038221b40bf8cec841b15d43c3872d0d2e1eb2041c5630b1215e425194ed041a3e6487588a5114e22a44558c45214e436c8aa88cf11da263c4c58bbb01ce2ce42758a7f30562ef43c0928f29a61e643cd87110e1603dc07a80990cda19bcc838ae7070e5a7427b84ef0e8204ec42288b700c6020c00148ed8946083487588a5188a229c86d90a71f320d5447188ed06da244419a957692232a945bd48eda31a158c1f48a6f15762ae43c094d30f36568c04c866d320e2442106c9ef21d6229487b820d01ce438c5df420da1d622a48aa8893114a20bc2b181172ae231ec63f95a306aa0c543a19241264a2c7c177860d00be06a45b3820d04e661d2251c563094626444c680e71f3243ac59c88a5114e311487b90a721b6446c8718a7f177e0db4c15874f0f962ef42a3877b0aa61e34c6894d30f36445404c866d0e12116419a845b1ed9128e60e874f1f3243ac4528c45231a27cc4f883550e9e3e6487588a5188a46344f988a721b6429c41e8563066a3a3447684a293e702fc4f94c43842223ca60ec56313de43acab888a5114e20f485390db06aa26646409877222a4a3c1488e6691db61dc88a82910e124f0416a44a386aa045c2928a2d18f22c2c55e88ed2f6e128c63196f918612c2e516874f06da5444b0898d1161527c62ba8787066e482a471c57506721a5cb3245cd815a173444f88e313e251b487588a721b6229441e882f022e1b242b180ad136226d46008355213e0c543a1870905de0bac79d81af052a300c3c0879b065e08542194be786765dca4fad53116f646145a548e3913e27d45b190eb114a22c441e8851225626dc4714b639f3251b45a549f5913e27c6ab8946d180927be4f88bac91c71a3c4d988e313de0d542b19877052227d48a2949493eb26cc3a7872f0e4e42c488890fb0dea1bdc5ec84810512432c57c49ef86aa045c292856318060c3413d84e106fa30c442797772282318c249858c91c71cb479d489f91c62e6a2e6c6c90ac6162405689ef29da27d42c788a5114e22a441790f7214e436c449915517ce2d8c2e68bbd0f02534c3cd80990cda0a2c19a99071efe09dc57345cd8b1253b42b1858f1152455444988a721b6229441e882f188a0a9c08b98b9183a427cabc83150e8649042e6835505d60bbc14a81af0c4622ec44e889f0e461e043cd832f042a19da60ecdad16360db4b084be797ce2efca0e8bba97cf431463f811731720d5418a8743163e0bbc146964896c70cdcbb949f593ea1624a7685630b1e229462289f1175a46347cc8ea516f60db41aa8aa5999a3ec24f7c0ad0b1227bc5b180ad154a1b242b1857917ce263c4c58bbf177a43ac1ae8783230e229445384ef0e8a1d1c86d877f2f2610cc3cd4be7aae243ac4549155317227e458f49ef93e227bc5d68cc53056291c19f921d12512eb67cc8b7e96c7185c145960306da05da585cc31163a129486549f98d1e0a2c4a68641320e028c4fc4aa58d16583a503c5630b1e229462290f7231a54f24facf99167127be4f889ef16722dfc5be874f017e5d044f9d51114dd27c67cc8e7093df54c45de8bbf319a1d3c05f95111d4927a605f93c28d0b1a1442749978bc617b43ba494f977e56cc5de4925a2ca320247ec47f00c123ce85390db02961e6c04c967291b7028cbab48d19e261dc242dd0950ee11dbe90a84f72f0d1cee2ab90888c6b12e431a4617866a597a29acb7d30f631f2245c3370e5a428c24544eb8a4a044c90e930f09d609541369275174d13ae2928113261e4de4053902717610fa68c68abc869b0d3476d4387ad3a40ac573415394fe515c53740ad870e2f9c0a98c4f015a457c623438782a6313c0568c471f3243ac5b188a5114e20f485390db070e3134947929101e61c2419a82d5052253021c3c387154a02b462383e9175a0da487588a521ee3e645b1812502a6313c19c848b283a312a245c753249e5164396960f0ee20e4c1808531309a45ea1f4c0ad188e054cab88c4e870f02b4623815313d10dfe1b395fc82a7054c55280ad188e0dfcb9d8c4c87070afc16a437f82a62a9447e8be7256a2eb4411833f25763114452811d015a311c4fa89f10a4a0dfc625848b18925edc6219531241a2d8c25196f918390dfe0a98aa511fa2f9c95a8bad10460cfc95d8c45114a02b445f8c4682a7054c625837f17ce0c940568c470a465fb21bfc37f175a054c625836d15b10dfe1b6875b192a04943ad98db06da1f2cbbd83658aae05c4182d6111e35054e4fa89f10e9e054c5f3836d308a1f2c2ab878f0f1a0c140928171060233143028f1b223a2342182c0ad188e054c5f3982b189a15841b6874f0f9627d44f88bad198a4ac4c688c49183a128c86596111615054e0568c4702a651b45d6416da56233120a9c36f256e31343c0874f015a311c092894e829b0c94b85884b22aa224c42490db214e15bc3c088f30e160524a69879b01ee03d404d866f029a1c44b1784f70e820194847414d8c2a183c96d8065022a423a056c0ad02da2f9c0a698f118950536056814d189a05b45f38153154a14bc2cd8383189e4a7c5d68111861a3b1a056c16d17ce054c552814d189a27d44f88383189e02b4192830d189661745d640ad86ca164c0b68be7060a312424089ef13e6) (q (ReplayFast.packedGroup 6 0x27c49488e9b1f5a23c447c812f026250e44348aad24562a724f8cabd186263a4631498d922e26642758429004631d44c691c506d24b4455b498d82ee0da4198c35d1f850b1e148856f0e120b1c94888f111f220f440183312dba052a48bc917131a10a4011899112bf257c2b8810705721a5c3d787b32d621e24a75982292bf15c42c081070a5e407c5e782b900c21a5c4af87af0f665ac4395854f0aa61e2cc11818908b63efc8a984592da618bc3bb499198ea20fc5db498d8852008c5bb8b3916fe15c4862874906b2240c4838893215a05545378173252640fc5ac988516f5259e55f8abd24f22aea48bc91712c7041ca8f42b99f5a3a6c59b82b9056a3f641638f1c92973eb474d8b370572412c7ec49178852008c5bb8b7f0ae22444537836902e64a4c81f8b5916f61cfc8bf832702460e42488c35f022605548ee891716f62f3c5b648f5aa7a29fa479c35b038123b61b5808290db409cbc094012a8261221b2c12506d61d6cc228cc521120d94c6d485b86d605b21fbcc79068644ac3c083f706591cee39d938c903f1a14c2847d184ea2c6a1c3d0f7188a446c1c347999902492c55e46c7883e1b1a3a0c28b066a469c08a4653977631f48708b7a8c2743dc0e045cd86723b3a1f4c33511e50afe15f82d6860b2aec55f91d9152107be5d6924b14dd07b61f48bbc822b436c853878102290686073918d1571061658f969728f5045694787991a1a310c1984049940e29fc9258bbe80575bec16a402380460124015806521d622c442888a5188a162488d811530a261c45484115a1d62294622911b0eb62ae45ff812506de0d0c8819805064a1e0463b92b718f1019687588b110a2229487b806530a2438c602406598f6457c5ff402b80460124056865306d64ad43ad85630b120c147cc90eb114a229c45488ab188a20f485390db103e233c88d8741024a0454c6d82fd03520a4401581ed0f024a3ca6987990f3661dc19880f5013219b4338866f030a084c124826104c607bc38584a90342342436f860f00ca641c4a541efb20e173458d41ed8eb60dac09282fd0536636c0d4975f21d622c43f588a9103e4ad45168c7d095209fc19a81a1163a066c14381b503da0264c83823b0cc21a542e341ed866a23d407180f300be2164af541a1864e186c0f7402b80460124329875b06d616242b192b5060a3e6487588a7214e436c4528c4522361d04092811505fa0a44c6d81a91152207c41e8a19143631e463b878121664a3ca69879b30ee0cc438580990cda085412484330056641c58c80670c2607b208ac5890ac64ad47cc90eb114e429c86d88ab119e0dac3ad80bf16f22dec4b3896316fa06843e8814902961e043cd87110e161a6c07b80f50cde12a413f809b0dbe183c3b292db00ca04547fc474194de2aec55e878129a61e6c04c866d320e296419381771d8d0c161b5875b0b123314c2287cb0aae020c0928171060a636a329cf9921d6229462290f7223607041b4841b0ca61d0463f9611066a2c7c3eac3271f591d0687191cf0e7e31da329d0eb114a43dc622911b03820da409288a721b6429c41e8563311a0a4424584eb09de61dca69879b06620d7404c866d0492098463d9907163e17360338d0889df31e48718c8089d71e0c3c08c8088372eb48718b7883832afc8718ab8810705dc68c4049804602b402480831f3243ac45288b1188a21440e090eb114a3114292875b2236106c27583432fda0c945108abb196a04941b78c7d0f026012275c41b21d62294622911b1152455444988a721b6429c41e875b0ac626cc5488c01196a04941b78c0302961e043cd80990cda13ac17e8289057d13ae4d989b715f2498c5ec84b908aa0ecc268c36f18aa4222251c5d30f0261dc1979837042a530a20dcf990a4a2dec5dc8b4a8383446c20d912b136626dc0e08a90883702fc8448a6e8107162404194ed041b43ac2b1807f041a24f48b4832518fd083660290f91801020e10682dd015a020c87588a7214e158c0a480f501e6436c452883d0a4a0a9c2bc807f08363014640893d0f021e64c3b83210e120a4458f819b05ad106e87b883d0f06473c3df832f281e0cb427787450d4e084c14b88450faa106a041c7530aea27f4041420d975a3e64875916916950126024820d07071d6c1b587cb0c2e02fa106d0eb114e429c45290f7107a3114106911b070e04941b484d1094631fc640878121664a3ca69870901e60264145868f066a0e0a251c56306ba473c87c873d18fa106617e829130ed0e1e55f941d157508362b18bad1f322f345bd4049809216247cc90eb114a43dc106838707930da430b438782ee10f2106cbad0f060d743df940f0d362db4257828b325507061b792b08107493c79f872d0a06589c42d407f86860d74602404986d659f466297e90d6e018495840238ac602b42e68083113e2d8c15390eb022e229445388a9105e20f486d889322aa51b44d889b517fe0d540248c01213e0c543a19241264a04dc17582ef0c2a183c01180f5052a06b403f87230f021e6c197866f04264b6a03fc5630b1215e446a85a70fa6194c10a878500fe106410c884502fe33c2024c75f015a1734041889f21d6229c86d90a7114a20f44549571022e14945b182a70ac616242bc8355283226c44da8bff180a08346018781251e1e643cd9877065e) (ReplayFast.packedGroup 6 0xa7c0b984df010631ec25d901f186601a416a87dd1b9e58ec9be42d589be0a7c0418c7b053b1bfc14e42c785aa09040799212853f0a7c1638ece8f9b0da41c842c7853e10a401187cd058e266432842c78852008c0418c6f0d1e0a2c4a68c2b00d20a7c26f8c750f0631cc6e7807b272627e47d682c7020e2cdc5bb47cd853e10a401184df18ea020c6378c7108120a2c3e692510e12535c31a8bb68f9b10243f683310c6b0da41c944df8106137c9ca87cd0c6a4e542b8901f104a2ae461681150a5e2f3c98d874f18be120489198e8904b407c9ca84bb2086030c3eecfd11c9603440678f7f1b9e0a3403d4115a72a2ae463b8fad062a045407347cda03e15c49d6859b0b3a536c28b8481095a2ae46168c7718be044cc74937920921d8cab44635a03e4e5419c838b071e1f3450e80130c691f361c591750a021d563e58335017d194e37e84511a96115a31acab918f231dcc9a8535866a2de226fc29f1d9e10a4011808318de0a7c50b8a1309be216c41244df85165dcc2148023142e284c63887ed2cba05dc5db836d022e1d0c07796110c6a2c5c93f8c2a853f10a4011829f066a041ca878b76853f020c214802318de0e2c30b81418672041c4738b7681df31543aa4083810603bc0a0829f275a0ce41c58335020e4eb40b98bcf203e137c29a8a6f157a20fc07c8a7f0a73358c09545358f9a244226fc061186631945bf84df0fb90a7e077808302820a7494985710b36167428b8481095a0a7c19a81072a350a7e19a81072a1e2dfc5ac8b6d0c3201a4ae68698853b0ce41c58173066a041c14e829f040a14d214fcc7f0f9a2dea14ec96714dd08168ed993516fd050607780830d92407c0a08bcf275a01841c5838f00250506077901f272a020c19c8335017e5a341358653028264d459c942716b1004e297879f0e9e335400985b90316002c0c487770c9601d4102419d98fe2efc61994e13109050663e8c31284e2ef2077c4290046020c19c8335020e2ddc07c88e701de2edc4c882930a722adc1b6816b053e3a1a077c33501de33a463a40ef86720cd45bb88e701f231cc50b927920b631c455b8753024a0da4885816b02de050417e83010aae03bc1518055053a03e42b78bab0256396458b82b7033a3952473c0f918e60e2c0958e930e125c346ab8307063631c45db8b1712b2386a135ca7f04d62aea434cf7f071a3f0a3eec9290f3e2afa20ac61902630f14097c27f0fb904561b5948a810704c420a901f272a04bc04188e310d2281c43588e7050e584419f81551012202c8d38b67177a15bc08a48e78d925a7432796991f6921ae64d8c2e90d3020c0988415272a407c4af8a6f19362d6220ac1310852008c0418414825f020c09888e3104a15c480f8bcf2636120429793950e9e4e943bb80c30e1218344f8856f252204ac7d68e4b11f204bc4018dcf029601ec10180c91efd20962148023082b10545db4651820e547c5bb44158852008c7d683112aee2c5c1b681772d81020e098808306d61b2420a9395203e0e4c1438b050c9e01ec6ed8dd306b6194220ac13101060dac214802318e210541c89689024510560bb8429004604c4471808318e61fb43c08c71142e0dacbf4875b024a0bf414c829b10d21f5458b819b050e20941638b1910da290c62e800701821052434cc730f020dac3ad8c2b00d221a40cd8287104a2c649a0827f1b6d21a66158069162e01ec1938dc28fdb31c4083873528962ddc07c8e9881070dac1b28cc501063a345e780610f3d04c62148023122e04c4434886b177e31d463f852b062a1d0c214898d252663cc6198c65310a18642bd848d078a3bdc47387ed163e219c0cd83e70762341a4c6c173157e0d5c4c2d18d16ce202a435c4290046245c098886910d6261476396032d82048cb4e8311177526160b9898525ce044c8ee8bba930b29fc47a8abb06b22612435cc7129da2edc18a94d5218a4a8c1ac860d0c32186c481870918562c5c0cd95eb13f601c452148698262245c2148023133221a49d68c75176e31cc86283591202240c8d390db22b661dc94882910e120b4c0cd88ef162d21a60988429004621a45df8c75022e15c4297901f179e4c6c0b98c3318ca120455f852926f2441cc744869922e266427581310852008c1988571203e2f3c98d8173090221a41af92e727aa2ec2434ca7f153a2ab4294869f078a34fc9ce4331976e31cc862856f1202469c08a838d06611026638947d156d04c64c68409252604c44f98c7f31e630cc2958c65094e01a430c922b10d221ac43383690fbe239c1c89263024527ce4c68409252604c4309c7830c260cfc1b492d111bf2aec54e8767894e5a6a309c391050e01ec582835d1b2110264c68571026205cc20486970f5e1ecc80f87090ef6184c55f8c9b1865184e96886c915762a74295873f0c321d9c30988de881326340b98131122e2a9463f8abf08120e34a454409990215bc27589f3163e066c2048b1985b60b1c1684aa5931a05cc0988917203e13ac9688a078d922aec54e80690c32373c7e9807b267221640cd8037148527ce14198a2931b04c448b8429004631c463a94ed0e7e477c55b83692c222c5c30d832723a504c648b89990ea626342b8852f203e2f3ca43931b207e1ddc384848102e61834434813101e604ac4f8486998663194c748abe8263)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45608a8083015a2afc2a88c7a822b01242b98083015a208c19f838711c2208c19f92b506720454c8e826a870f2ab4c8e8c5e8663020c056856d08ba1224030838707920cc43c183db12522ae4ac3869f0e1a29ba1e4c061286a4f142dc85bf0d810e1e04180ad0912104c22e809f0ada0e1c198833902810e1e24484130af61e0c1ed8ab931ea2aea198cabf27d631ea0a0c5730ada4ad4b3297f90cda1c24221887110ea31144498dad200a0502102cc6128fa2ab20d0c049010606840b98205275e0e1c1988c30870f06841028387079201240b988ad0efa15f49d78083015a15b41989195184a3404a4143c9809205cc9d78083066230bc7679279066a2d621c3c049034205cc10293af272a020c6198331815a027c0348df50cca3662102c049034205cc9ca8083066240fc2a4910b040a2ef4640883f16fa3b1cb018311024508160b9903f0a92442c3ca8481015a0efc0b993950ada31ec3c08a0f2a0e319410288f0866301240d09395070e0cc463e8bbd190214ac41f90c516fa240c449915508110cc604180ad06620efe04f94d32c6e1fec92c80e6870f01240d0817306d215049ca838718f20efc083950f16f90efe6408049010602b419a861307225854139953318c50e1e02481a1010602b41988083015a58dc8ca8c77209e1fea198c173272a15b463d86730f02283c3cd8c6511e2121c102c6a313c906860248083015a0684297820506620e1c5168a29157a2ef408983572ac64b9c07c8c8125162df21c3c083015a027c1c387b929a61fec87b943911e90e1e04180ad013e0efca6987090ff631140e093a500910cde3a78ef90cbd081602481a1010602b4a438709040a52dcc868b0500f60a2c7818dbf04ee2c72102c337040a31e455e83658f064b42102c049040a068219bc049034214bc19b8a2d14523204a158ce8866f0124102d4870e12020c78180ac8343020c05681a106ca027c3dc838729a5068604180ad009206841e48083015a027c0d0820500920cdc8218bbf157e201ca694337810602b4102809f0ada1e04a6987fb0ffe201462291551b5a14ac19b857b08260f6c29f848502a50cde5d8918d155906861028083015a0cdc04f963729a6424c0d042058662020c056856d009208141f48c81157a410cb46861118c50fa604180ad013e0a2cb2e98b3157d081604180ad00920cc410283c999022af4821977118c5081619a8ce9157e081463f4365957a51f463e4331810602b4198833798f2154455e4331813e58dcc598ab8844f0c6ca5641ef84fe027c49c41edacaa13120e0cabf231a2efa0a0ca7f26f22ec2024c141044e020c05690eb1f32229487b8049038260ac0f689ef06d261f420d41edb0561494396960f066e027ca5380f305b607b4c39822d046e1e5c13f8e0283db0da424541c181060cc4056856d145220940e08bbd16161f720e0d0eb114a43dc1b483650c2e13ba024c083066202b487588a5188a3e640f6804903de29bc95a89772439012687588ab119e229462285250e5a583c19b87710cda18340e08049278a1a6c90b81a1093a1b620e0d2b530e60702198c5250d8d07b60f688ed0f310ae62a285530f6105061138141010602b42b682b9156e60ac63a8331176e26448628b7712022414396960f214e233c3b8866d0c1a027c0a3987301e631bcb5784a12d061b82198cab7044e0da419c848b0ca10ae62b682b9176e46349738809101a31d485388cf0e9e4f148b9869b16ee5824396924d30e619b43b8853118de183461584990db10ae62b692b518ea4e7ca1c88110ff624248b98b7730e6438c6374141844e05045db8c73010602b42b6891118de0a2c15c8ab7079231d44c88b77066a0cc421e43c986da185c66242b98f020d5c6a990e1231a08445bb83e9101105061138c73142e284c04180ad122231bc42d8c750792041c5bb82b901f2050482d828b072e0da455b43c98ada0f2455b939f0e822022488c08311e758dc05648e7a35651544774227810602b4abd8226904b3e645be47dd977a55c4640479781ce55c463d41c1a1d6229487b88f3243a0702204cc7d18f22ef49209243264a1834bc28b1c844f089c6398409020e2ddc07c83391d3510263ee8c6f18e21e5c63a8409176e535c3f6c7092be11026638879718ea102419b87dd18de0a2c31a47dd98e21f74083987b16ed1f766388083015a1e5c63a84a121c60d7413f8905027a1f9c306861b2b4a5e1458b4797866e60ac41192b5156e0cfc4c28bb6844f089ca7680830d8f32ec05645c3a32a14d6a4d87fa844f31c43c980830a6a170c55b822707922edc18a83351f59089e1138c708b871e04056993528162ddc3fd88f129a61e5c1458335013210ec33682450bde3f2229ac0ad2c6e31ba058c0b1078a123c9f844df895e3d146ce85c285ab4cac35680b312d10a7e07c916e853b3a5c37c8653083a1b1a113c10716ee1cd4a25822681070a74767829f053a536c04193ad18ee3b1c18f8534853b0a7c041817305aa137c80f84bb0ae20a74347828b0ca61be420e869b0fba2a74556848f1fa11f763c1835f2f65137e2b88ab90226477c8ee873d18ee14bc80f8bcf26361ddc6168c5f09021834c74429d85aa0a7c0b984df01060ce41c5901f053a1f721c3c3870ff51f7655c8c2d18f20d7c0348dd330fe01ecb088b7885ab) (ReplayFast.packedGroup 6 0x1940118c71064a2854508809b0f2605bc5db81170e8661a41a091a3108e212c4f180f701ea20bc41e889322aa0bac177900524824c9414a860f0c2a012c39188d50fa6169c1098785065d05be011806518e2476463a832523ce2adc94e809a80cb05bc024806517362ffc600809b009206fca138bd9009215cc4708bf304df09fc58741bf815a509c2a0416f809230040328b9b062a1d0c08b8bff01362ff42b190eb213e568ca62904d114a1c2457c8b4b01e620bc19d819b05b20a441aa82ea827b1b0c75540658092300404d806500922ffc0b78c0504de02b42b684a1037e2fcc871807f04fe24143b3813d0fce2f643068b3f204906fe3c1857d037d09be0248c0517fe01fc3b3854082df01244db89b30f0e46fc844833f1b4e2a4408981551012429c21880ad0ada5b6c8b98bf316961aec35c833b27ee5fe2032c04917fa01940248bfd00462ffc137812506de05fc13f809f02de029c681426f80922ff487588a5188a02d688d8a908137026c1d880b518fa31dc5118a1f1776053608b830d0ade1e041a091831226211c424882f107a436cc3b832f25221e6c14a86590ce21c8446a85a70e9606bc17740b58762026c05a8a19143631e4073812f8e86045c2b783250f02460c1a091a3235a211c424884b01ee03d414a882f107a429c86d889322aa0bbc19794d325221e6c9209325009602043888659191d02d61d8809b025e2ef40a68743022e28ac51383250a560d04c3491a313c6211c42580f701ea2084417889322aa0bbc17596ed310a4904992804b052a30c4306860f0c2a017c39190dd11aa318c2d387d3042a1a7405a827d04dd0536a368c72825f0ec404d814d025d060e351849501661b7423280df0cda4a520a6c613064a1d0c08b970b108e20bc1a482ef10964554992805f112649043068183284e21248538879107a1e040a6832f29a60e841cf89e104be035486e84610989184e4c7898b029918468ec8bbe825f15bc1d8832523ee04ba2dcc89f176d0ec60248bff18060ec45fe8c9f00450ec60248c0101360ec22a0d01f17b10ec60248b9b0e860c546018bff2c6e45fc2a0409b8092026c2c4802329da0ec4bf388b110a216e4c288c788b73026c01185b9193e31da2dcc0490136008c1d883250b1253b4bf643b197fe327c601409b8092026c1d885b918fa1df463b85bf868e0a1470b45b98092026c1d885b92bae31e22dcc04901362d6c1d8cc0307622ff22a0cbd9203e02b21d8cc0124f22d2c39f8bff2c6e02b480f8bd900d21864253917f064e2be40cd846717e612b46ec8fed1e463e841d88fe488cf129c34c886507ed10c6024815102ea10c221ed37326f1026e024809b07d215b404f8b5702950fa65ff96371805026e05680490136300c6408c7318fa4794192875b157a04941b7848b07d20d0c7d743f78a5601a48e643e998f2300c1428a29145a129c24a8c3118c614b4bc0902725361ae405c84d709aa0d0cb1a828f1a3d026e02480ad0f0215bc1f4809b180231dc6388c7f157615c43ad812506de122c14283f722560d0c42397371f7a35146a48f81108a02642a043f7944a288463b8c01094e12545d78c2f18c22dec2969781204e4a6c35c80b90176135c26a9635051e21b204dc0490136301463d8a2f1466053204dc3e9015a1d6c04d843d157204941b7916707ed10f62b78781050a04bc2b8846706de122c21e84c50af61254895834310925cdc7de8d451f020264437854184625cf221ec2850ade1e04895834310925cdc86d8099087913165008a050299119e493892b029904be5088a150299026e3ad85850ade1e0402489b1136a2ffc5fe8a910ae204941b7848b04fe13142a0852d0b724a6c28a8bf3078604bc35180b30c1e1854233887b1106429c86d87eb251e052c948879b01c203d407b809b0e1619bca3745b98a9a348469c8231045e115a097c3c3079604bc5f9454197fe2f64034861909de0a3c03d8dba89df0c046ec81fb03ee3e22262c571136e26cc253849517b22fcc29683cb2f02409c94d80b90176135c26a80212802028cb7f92a689171cec1b781250eb612dc2ca9089272e155cc65854a890b436c21ed509254d0fa60a88049015a05d41f48c01083631da1f4c3e923ca2ff4218d29319362f6220dc3450813044cb9643e9a3ca2ffa1edc49d092e30b21e4c6410336593a1c3c19b320e0cc6abe823c84d732f44804205800a10c20d0c3673239020e04186ad0d42317a0a0c4b10b3d04561b0991c8107544c63d404983420454024857302e6536404180ad013e37d433283391b325b0458241158342020c0568115013e01249308141040a2a741358aac840b050408a8083015a027c0249261040a0cc4a1c9930866302b46328c3304d712d424d80691c2a19946ec42058ae61e1c8a54141822a020c056809f00921174209848900c25dc44948339028208141e48aba840b2afc3c1873f268d050603087b7028104560248331022a14bc19c820504d60e1c494892d0793561c083951f14dd0e1e3c18083015a15b48ef9439273e1cf43fd8811249a45cc484917d16f108162b98407040a24a4a1a426b80920ce451a8a312b0e041ca8f8b7e840b044c2978573010602b441184070e9e0cfca1a924d2ac603e44b24115809215cc08a820511c209ac55c835d11bd09aea3e886b18ed)) (q (ReplayFast.packedGroup 6 0x47c203fc06500fe02c404e8abb035e0d3c90e8c7122623114423880921b6469c8538a25144258fc9398b7b0fa2066c0df81ad18f906fec3b8779251d06be04e807f01622aec898881112120d3c50f8a2300ca1b240248c7f073e06cc63e8573246e145c2d38b7b06ea0cec0ba8ec8835b0cec33d409d81620274295807f064a4794bf68ab6813b01fc058806500920274175412f8d1218dc37e409da0860c940248343013a1e1c93097112de21a6c09780ad21ca064e622887922622ab486c8a9c825f12ec3b040b180fe019402480b1068604bca768c71041a064c94e946d0b71064e6388c7d27ca5c943c085b9024a0dbc3ad9804825f04bc63f904318c2064c63e929d24c22eecb8a8c2e8327410c630827b0166064c92280ac8327410c63080b30ae212ec9a58c2f00d20f1424780e10fc21f8c43c90a708c6534c20880992f3904be0979261185e09ec034859924c230bc034827b26ca06b418b8192835b0d0c1be884b22aa04cc07c819386762dea097c783068631f42b7827b23665cdc3568099013e318405684b50ae21a3c95340b180ca01fc058812f03264a7402485b900fe0d2403291850a560c948c1884b13c6224c5bb87ed2dd9064e024852b064a064c2dc812506de1d6c1a197ed070231cc42387812251064e8c283b0825f02c4097827b24c215cc3c3929d20860c941a1837d108e2124425882f214e45548ca80ad29b645d428091932582057c34d84fd0822064c5d38be711422d620c9c27b064a0d0c1be884b22aa211c43c854123222ec427a80b308d104be058809d84f6410c19286c906860df44238849109a213c41e90a721b61f9c8ca80ad0ae212ec9a5809d18c630c40598069091e038204ec3430ade1e0434894d30f360cbc04c809d0cda085422b84550326104422d8d131a1e2252058c3250a560d0c058893d037d02c61a183250162498413d812f00d206b4056849b316106b6930812f00d209ec1a1832526ca0df44259155026603e48ec833b16fd04be8ec8c3281630d0c19286c901620e0465b8848816310c42b7812f05ba0c941c08847109220f485390db09d64a44348814909461e6a03fc0650092300403f80491522446c62288a5035e30140d680b117fa3fec01140b18f0e0124548904324c25c445f98bd90eb602c20d6c049035e3014548911b188a2294405915b1012469c853835b0afe26d44d88c030ade64d4b95878129a64a3cc3b832f17fa03dc07a82150426410c5f980b7035a0b740f380ad02ea536a0f3c80d10fe202486d8811082614fc27684cf08c611a414b84390d5620a420d879c835b2a4408989b5136226dc4d98371173603bc3a182950b9206b20d7c04928fa2a4203fc04900ca01fc0f38bfd0046158c60081af253a2e6c08b8743062a27d41aa849f1ff613845d98ff9114a2f6457c805f105e190c144819b260506be600852b1976300a0d6c31506aa0bbc0d681af25b5079e03f8049180201940f3904317e64a749308b9b17b202cc30741e7809201fc032904317e6161c6008c030ade1e0405981e7173604941b7875b272e422434d86af0a8e153c2ab919b271a05c45ec90553012601c034848f0e3e145444185950fd636c46e8824901c1079e8218bf30166045c3a1831506aa183c5ec934b015a12248ca87fb105e20f44f281e705dd183e2bd852b2a06123c1e287ef10f2559c313407f80923004295807f041a2ff203fc049180201fc03244618d5a1224230407f8092301403f860f00921cfc9308bd900d21e0c30880ad232a027c24d87fb100220f487b87e7065e1f0c12680e28c231a342b9873f009212ec9b2833b169603e418f81330fde1fc487b90a7265605145f98099254d183e602878300fe1b24601856f24f24bd44808903214e469c86d915b065e44543cd870b0e22183c16e91950292128e07a84a28c1f08545a5807f180a26d44d883731736045c18a88ef29aa5fd457c85f7048e0a240cd88b71dfe206c0ca45a7862e5d622ccc0ad0936569490891948a830c94a8183412df91316034849b2b491186a4f934488634764640412f8c2247645178a33025e320220dc711116d0ec65088a15025e31ca1cfcc7115762f0463f430581661c7a0cec49d103d05beacf80ac813715c4245859880cb01940ce8c770136476463d409b860a01940ce8c77013605bc3c3908901ce468cc3480f91cd2212c44990050e120cecbfc430580ca067463b91e515710b660ba94d8833b0b640b78065033a0d2413e830d022e6354b908304861f4364056419d85b21d0c2958065022e0b7404d816f0092575cc348341073e212c13e837311264554187819d211e183402f90dd0d86020c7ef439f8f0e1d0c295830d0ae60d0413e87690e125fe43d682311ef10b66032809b05b22eec20d8abb253a618c63f4305815a407c61742d980ca0c940b7809b05b20e7cb90970b015a212c80f9155060a2e9a1cfc285064a15cc94e95d72e4244ac1a180ad108e2134a0188790fce233c6199293096e060c6329027266205945d78b7f06763e9a182c32522fe13dc8c842d980ca0c9418282d92e4202b216cc065064a05bc04d804902ea0a1494991e705b22a748df833f28050c168f38a7e85d70c9416cd1e7060905be03294ed02de31dc5dc8c6e82df01940b782d92af631c216cc3252e4106fe8ec8c7482df) (q (ReplayFast.packedGroup 6 0x543c537414d86f205e4b8e414b96f204ce089930a810701b42e481330296020c0a695b115790536ad8892d124e24a449590eb2f52229c55f90db27520e7a0a5c083156e31cc1a2856f142228545098a170d920554404881121b624240d98c75223e0e7a099c5c900da04cc01195b1029a2af2099c5c900da2adc639834502aa479c1908809162e066c0df408386f216e404181330046158c2bc83790e9e5c3c3bd816f0a6620246228811214e22940a597e72572138c216853e82df4f9455e416d834a08fa0a6cc9f157104ce099894f14fd04ce81b834d157d020e55b991b176d01b62e4816d01065834240857302664a74c8c806d0dfe466cc8680ad160a15b404f814b0f322002036c27b029a0e0408387530a5e01b407c831724d61ddc73c8c33040601a46c1414d96f2642c5bf4133ac1a04cc37f84b502de02b403093c50f6e1a6c1cd8a028267583485d8587029a1d3c4c492b7278a1e1c19f816302be05945e48107030a09ec2b9960d0a5e03e418b837d1092212c8539155028a04cc04f80c700d202b466184b7013a145481a89df318d061659c827b061a045c1be88491096429c8aa9195232202b425b8b5882df1bfc056809f0ada15cc8cd816f30e60d1c3c1814b0ff61ffc41e9155030a2ce45d380f90e2106168c0830d022e46445ac416f977e30cc18681171082052a036c48118f62dfc58f80f9062e019c5d581330ada1fd40568867095a12dc632806d18650536b06814d2c1a45440738347050a437cc8488490d3e429c5d89195095a02b20a6cc7b177e0a141a0830d022e0df4424884b214e45548ca9191015a12dc61940838b9205b4041827b0686053437f80ad0ada027c3b6830d06422ef4c868b1c829b0d0c13d8c79029a2ef40f38c8109d616fa0a6c30d022e0df4424884b214e45548ca9191015a407c61840838b9205b404186ff015a027c5ab94d2810717240b68083029a079c0c2816e829b17240b680830a5e211c056814d2b3e0baa0a6c82102990bae0b685c901060de419e8847015a15c4297858702de3504b8e874f017e33143e4816302be5e620b7cc7b16fe0c5c35340838b9205b404181e702de06142b78c7b09d658dc895828506865cdc0568849013215c4256848482df05bc0c2c77d0b7e286c50c869882df319463d8495016644ac14282eb109a066c3f38184810717240b6852f0106211c0b7414d9316263c34c40838b9205343dc877d06a2020c390414d8b9205b42978847015a407c892814d0902039c5d88bbf174e616c3068130908f027cb1b80e7305e48bca69414d8b920c3408b88472e16212c8aa919113c227740a64847822e0c346169553305d20a629488e6904b60748064821af9e43bc13e8b788f331f9cc7e46a7a4425c2a0b6c5c902da1a9c20c879906f205fc5bb810701f20c5c72c47998f0616fcc398c6e8d4f17240b68799142a28446398699868e15bc3c1827b0d3244ac2df963d32125cdc3a3874510921a9c04f8433309d1e6601191691ff51b1e1a886c682db17240b688210f3255ec63a482186f24adc1b785b906f205fc088481f9f322e4a3f9c6b7278505b62e4816d0f3231d4640809f093e64bcbee416d8b9205b420cd57b004505b62e483790fe616e40b68c7318de58dc20c47f38b920d041868117103e14c43f98c2a903f172463987810b92284450a8a13142e05344898c6f25162dda403c6c301665bca274c0e723522e021c0c0f9062e0d44b7590e9070213dc27492048fdb1274bcd47e38ea61dd224bc49721951f76bfe93c50d3625945b6896b097e2d623edc25d1ecd1f4e12e8f4c8fa311e4030479d8d2e582220cc74f0b920de40118c6f142a28443ce98510686053442385b9107a04941b78418829b17240a6479d804631ca3ccc02318e91cee1d4873a8f2f146c241923c8f2b1a344b682892a491de624d901c8ed3120c77847418af64f7239dc41108a1092662282488e4719f411f472184f646ca1e4c28907911c7e5e381ab164d1c46034831724cd1c3625a8dd88e171bfc7a146ef8e1254fa370c63f0a62509236cc0fb1d351b1e13d8b688d5735bc816469d8d423e42109c51f0ea6084a015c33b00551a66895909b239d00ae3c183470056052234ac749286d1a4625095a48d07182417f4017ae9a00f400b80a48c07180c81c402b81e600aa22bc33b25110ece30983b287d721941f543b388aa115c1d9935883b715c40ed467b895a4bb2304c5150c12617a338c83f170919be3b987db0eed197e0da82068ca31a841a8877d324d18de1e2848310f24b92319c0bf211118a619d95388c2b20240dfd0a7234e06fa309c6950d050bae1a182ea8c23041c08645c996ae44ea2d3c5710b3312b4953412f851204ba2bfc569231e4304524454183f213f63ad836f2bd913d69608681233d13b671c8f7d1ea9138601a983d0149133e11e8eef0481128e11e96d3048110c637786e32bc64c6a20dc2d7073d0ec61d389a0873f1dc431486332162451c9ab416d8e9e04941b7975f272e05b435b806085af063c005801d0312041416b43499df215cc39587ac816316d4058430ba28e4f0a15fc66d057d0bae9398847109220f485381bfa1b606fa124c8470615084e9ba90b6841b2b8459241e78a5e06be3a7812506de64f4baf879e825b45bc253812c816316ec360409d8d2e) (ReplayFast.packedGroup 6 0x43540244685827a0122328c0f90462041c39a839b1d5918f61ae87668c231844024423182e639ac024422784fe591a09ec73f322d01f6328807d00562d346058c0d0efa5e545fe407d805601f45338a9915361df4bca8a9080fb04f40158b5300fa2d1cb1b8b4f169603ec5e5870b168901f6015852f0dfe2d3c1138b35024a1d4c0838b4b01f640b4384863d20f22b54141806700fa12545a48721253501f625b8e9519c639f46c4807d0462358231ec02b169603ec31e8b44844f00ac37f8b4f0ae22d545a9877d0ade256c4ae852f0b02041c5a580fb044e4a4c3428b492f020f2c8138dd702ca05740b0836312ae337c28a468581f645ac4c34227822e00ac3538b44821314a43a48108827b00ac1138c030a3e132c34280f90d662e8c09e8bef013e2f2c0a28be10ffe200444487e714821c2483c870b1602304414180670d2104f601582270d0a300c265851f0d662e8c3a9812513a2274c08380f90a5e15c409e84ad083a1abc94d902709ae02e405d802101464aca357c02b0d5d04f637f802b18222fe434f813c8d6715f407c802b022e1d24a2b87ef0fe243dc44890a70786481c0a287bb013e1a6c5f7867b0dfe2fe434f8c10844f1a14359877d2f2a03e401586b7015a58dc04f8bff028a64343ff8af922aa089a35bc6850d661d4c092877d2f2a041c07c852f00561bfc5ff86b7096e1c44bc0929b1276375c39c827f20f21c861478cd68e2300ac5ff8bf3092a0cf474a46b78efa5e5401580f90c7a2f62359c77d2f2a00ac41f8b9a8d5f2f8431ec069067a18f2353d16f2d461fba084c69f078a042234cc69f0d863aac9558ddc8d0b00ac60c8671a9ea3012328c02b00fe624c816463d9d364aac6e7427184f209c2313c6ad091202ccb0c45c988122f8a2dfc099265116e638e8719192506660cc80488ab7027c57a45338eba2dd228bc6c5048113c6853913b00fd13ae0cd8289041113a67eb8ca51c95138e3388bc489bb5a9479e42158f0a0854197449d8ad215b40564485896a1d82216cdd703b500ae2e4802a882b129c8bb4409892a10521f6c63d096e506c46e43db897a4b3a015c02b00fd0f462b598f6873f09ecc4d41c9839241ca1cdc27531290e06753875886f30de4770437d86de33f21bdc75306f50d463ad98da850315a4140434f89124eda012c02509e10d363a683ec869715a45244027804e29121a1c04125a50d062598a3680571d7c01543178d661abc35b80610b8d0c3e9e286af0d665ff403090ae860b353cc3c40e9811e03a2176c75126a10bae1b79826850b14ac31342818a3e137213ec48327f109d63af965081fb03f48ea42498bea1f120f3c48f31d10706a688df1019a359a0d9c0c91b0106760598ab0830b48a47a0416f8d5a0c120b6c5830eba0f420a5c413030904ce344816c80db0e941d388fc80571724036802b0266052a0a9d26d12d904ce37f852f06f261ac09981530ea65f4c7a187730e1205bc1a981e682df2af452c88c30642478c8f7415382660de4c35819d02a61c2485f8bbd0dfe2584056415383662ef43a4830d10664e4c58e41338a5e054c0e097d302662c7c1a7913104ea0c848db41338a5e0de491b8547049207043a981530a8a04cc4d093c30f960cfc13e869b20861bfc0568f4302dd09f635986af208614bcbe986ff015a1cbc393911d1e864f1cada8189140625244ef86e90dd61da20e0c15306f261ac297827d19022efc0e090e116fe3cd41e4427d86f214bc72f9236849314bc8559393274a07060e08bbf04922c7a0a9c3790a5e48dc2a386ff015a24b44948abf0e9e410c9e187cb155a1a6c35786b3067e104c90f911d14de0c5c07c827d1092054c1be97d304ea296213ec6ff26be02b20a9ca7f14de0c5c42487f110f620c41be815323fe139c128846883cf42fc58e8c3102260554190927083674274c8d939306422b9a0ceca7f30ce2af20c9c56f108505be0aa9033101a2d64c928b6c829701b4015986d0b9201b4015816f02960d3c0c9892518f1064e2048a1b143225ec63d414b82de0d3cc2a814b081231e20a5c34f029505be55c8abd02de194455f416f8ade0d0c13e98552c79052ea4781548267156c91b40838e9e14bc77c8d9a8057020c015806d0b9205bc0a59873032604cc5e08b7e8327008c2b192b72ffa0cfc03090330fb905bec39816e829761cc5bb8ab7029631d41a980f9062e40cc27281930ada14a413980ad05da30aa0a5d7fd029624fc62e414b9426285c9e297fd12d6291c34d8c5d061e30aa015c08300da17240ce81b30056158cb93814a833b06cc0118563033a2ae20b7c37902f205ba0c9c155062e46da088c4e9190d00ae01581b3022256c40c98ab9157e29641a381e6805706cc08881930ac6008c396907907b64ae445390a7114a20f462291310e5a00ac55f41939e7e158c39693c50f0e487c34d87710a2e14c401182d7216a0f6c2c688a503260a042d798c08327064c01142818ac6362c49697271439079e875828106424672088c1b30222079c1a5921c83cf008c2b18a7f15721fb455f411186f205e495b833f0366158c0118111243a29fc55c8a59093a1a14913411180464adc19f872d0ffa0f6c4a3811114fd06ce0d98c6f156e459463a41b3a56e0cfc6378409156d06162419322829b0cfc819408380da020c0a6416f820e)))) (q (q (ReplayFast.packedGroup 6 0x373cad68f4d039656b47a685f7043e3d9c32c85cb04ba392c026954f08de3f4436986771182231440e8815117a24d40ca862100024af41848fac8897172c21480251032206c42e88c7101e19dc7e486d308963f422e7c25b1f85113e2fa8dcf085211342278fd11f92608436785cf1cda203a46fc1d51f59210e83f884290a321447bf88df1e9a23d612382251ecd21467bf8fd710a20fe601c804f03e601ca03bc04d00ed07ee20083f8838b0594b6340339e3a00cc7ea8f7f0bae07ec7a681c5126a206c4638ea11fae1f4c476c82b07f507ee02781fb11d9237612895411c951f4e1238f668b431f4c7b343fb84a2392a1fcc6e911b90fbe02a871483030fe40c043bd8456087c7b382730b12373c1de8fd10b420fbc72582611d9e21a40bf43ef84563c74491881b1136175c10f8f672b0635dc7e48fd707de097c2648f4d07ae41fc1fd8fd291231adc78d87fd8ffa3dfa3e9c2471e990fe647a8fd30396514c7a64181843e3d9c2eb88f51fa61f4c1eb83f91f9222440c08fd71036226c1fd47d3806a087c7b384c90512588403b8e4b009e1f4a47ac6f308021322476c0352ba510d621a893691cf127c61045a19e3a239c6e743fb8d96569a1f7c6c90de61bb47e98fd707c6569a1decf1d090223b47e480410b423bb41de83fb07de588a2d0cdcf1246206c44d967f0bc217ac7e98fd90b423eb246ac8d50ced23b678e8dcf07c210d449b88e783be3eb2448cd772b5a224246fc1f32b5523762fc82012519235632c8f669187162426480d51fa122de12c8fd6916309947eb48ab8ffa3d9a451c2631ecd228621c843b1fa20fe47e4489f851e0e347878122804f3f240138fd0912b099c72548918fa6392a436c46f207521ae5f48bfd07562f6a42dc28b13290cae19592e090a3094c7a6484f8ae659920a0c52d028119a63349808909b09347b3484b80ce342a424c0af01662a3a423cdc11c95210e1328e4a89d3091c125824d09d11c7638e8fd890830d6c36c48338ad65efa1a3ca8d0ce62a621a2c34706be0d146094347952a0d1c5654831812a419a410cfad1e3a3c3c0ef95ad1b9d1ff61268fd68fdb19a43c844f98e7e1df427c47dd805615b42b78bee8e77132c1a5873b0a7d1f1608b91ab026a45bc581805f22b22f8a135d0c506b209aa3ddc02b013e2a3234ec035276116664348ece89c72d1c1d58b4480fb01f42cc84e306be19c6bc6804889c7166403e84e3170e19c434e8b928ce319c4024902d2f1a1c24a438357168519c65c885b9a2120122271c5990b72138c64698cd00f916e633885b90f0b521c3b6c709205a01222dcc049205a1a742dc467181f21a9c024851f11461ffc8aa945717a60ce4c43459980fa00ac2cc8671169a2ff4b6b8d708ce300ac3388e41169519c6338878502a261ac01598e1180519c6089802b0eda638403f459980fa05440158c0d16aa166460b867130d63062338c02b0ce22d522ccc0f9022600ac18f8a091a62558460c80990fde1fc42b98c45214e05242b68bf10d2e16649bc8bfa8f3303e4bb7478586ce61fa3b6d6ef16a11da613f827716411d8613b88688eb32f2c5f0474daee22fda2e4c5c917f504f671280e680fb01f434e813c8e430d7436cc27f10d11ade1258e4a8d3b0ce436c4535862a2992271c339033104f6015813d169a00ac5aa8b4b0ad203ec271852f205a052438487fb21ee43148558b3489c700ac5aa8b4b01f615a45a8873f0a6a052209ec07d027a03e40bf98ec88db01a40338af287eb019c581413d827a258a118c15d2041084e35086ad17e904f6118802b04262a6c548813d152e0ab629786aa842708c407c84e306360c7c0838213055a14bc3a9960d0eee1dcc2ef8709024a14bc2c08ceb0ea614541f8802b205a2f6457c8069321a36345ff846d07ea0cb613f869c855b041c18f831b024a15cc07c802b15fe273c4e5807f0f06147c85b913b0e12355c15687fb033e08d441e87ad065a49b434cc33f0a65084e0158c17180a14bc10944e381f2557a118c37304620d74c32423181f200ac5d2830705261a6203ec07d0462138c5388b87170a1adc390874d06d20494c46829106ba1d623a6c36912de2e0cb378fac8e431adc1b48125170a2e1c3be87210e9a6234148835d03260cb438491a71202438c9c98b808e9b24bc5c247218e421d323acc68519951d3656d836906ba09dc7c246b7970a2cec5c390c51202429c947868581f60122271c07d04621a1435b8ac3191a138c3a98369024a0bf414880f90f061d341ae832d234e24048718c851d3a0b249c9474d89c62c9418d836929111c861b48287071e243a35bc6a700f91abeaa08fd68d333a4c89f8f9a8d0b01f4118869919121a14646469994121abc64546518d5a4afa118c65104621a6453b8a790efa14bc35b8a732c6e29ac80f8bcf224a29a453684810a5201a40848a650ea6521c3bb87090c1a230c9ff922a8d6f1bfc535870b0d6d1b6602481070db11ade53486b3a6ee012234cc65104621a9c56880f90a5e1adc5648699203e2aac04f84a1028a1fec3598ab30e2312c41e59029306a3852359c87909421a7cb3b46998d6e2b2456880f915461acc0348bcf0d322aca35bc0f90dfe1c2c359caab15462f2c02446af8efa5e5402446a7a9ea0122348c6a10d5a2dc2328c2310ca229d453b8a790ade) (q (ReplayFast.packedGroup 6 0x373c10f81ea804b087c706809f2b1d00067ea8d431a82009c01286c9000206547bf86d51fa606c60fa81e0832b000401286c91ece3f546a18d41004e09cc0f881b11fae56b478d8dcf03c2392c7e981bd032a048c1308868837b07c414741b183e21b246a18d410d9607847e94001847a00041438994800309cc7ea802703a20724091824310d2228c7eb8605036206f47e980010409016678e8059004d074601286c9051d07260e488211fad07267b38fd5004a009c36588431fa50096013802503a2077c0f881f31efe373c1cc83930392392c12485d083bf07440128287047907460e88f67004e22447bf41d183be009c0e895ad1e36373c725822b03d7031c70641d1804e3d9c01281df05163f5c0e88d431a823eb40f08fd303d623f46e741e18bc607ecaea41df847a3d9c78e802503be3f5c41080251ece3f5478e81df1fae009cad6828b1b9e196459086d304a6090a0efc02700b2074613981818246098c43440599f5a077c0f08058804b3d9c0138025030207c40f98f7f1b9e07241208e4b0ffa35e40e64181804a3f547b386590056009c78e8243047a07e40fb82891fa6373c603844b077900967b38027004a3dfc0c08f1b0d6d060601288ab1efd01667e995c11b9d0096012802703021814ad68f1b037a06ec725805b00b23eb46e7802b1a8635041338afd03a20992133cdcf0dda033c7e8418183023d9a132c1eb1fa506067eb8ecf04c609944238fc2804b3f547b38659004e3c74121823d004a1814ad681bd1b9e208413340259ece3f5478e823d0486175c32c8027004a19dc2148fad03020a3a133c6d308520812129c429077906060158fd5004e0814adf8fd30dea07840c083bd15f500967eb88c5102a0994725907f051e3f4c37a8929004a373a128d5c92b9638d4276424980aa0594b5640e98d9e03a46db41fb8bfe56fc02d893883a3178c7d541b1845607e483f85ff03161bacae595bf024e001400a805b040a06c43ad940906d61f2cc4885df017e5a446ca82da8363375c361902720c1009e7a680271efe06c401385a11efd072e7a6827304b61662013c995050e009a0e4cecb1efd00ce3748032838b156404986c481d324947bd40778f0e54e2019c5f910d9009e0138fd51e9a3dfc0198fd303a203a40e280390392383412081cb04a2392c41580771fae0f5c450824883973dfc70680d71fa107267bf88f5038b3dfc11e81b184a2094c3578e4a81d33dfc0e885f701d2094c7eb88f50c4503a66e78fd51efe1b5417d81cc8067009c7a681b11efe3f5401581c90396373c01981fb15fa071412080e907f507160158afd07260e6411281c51da507ee36b86cd1fa207ec7eb40338396373c7ea8f7f03923c7412282671fa210041a184e11f9210a4019426788720f5c1fe84351f91072e0d88f7f039623d42e841cb9efe08f412980cd1fae036472585f910da3f420d8cf7f1faa1b240e5875f04ce3f4c37e86f70bee172c0e882510c42392c45c881d036220ac3e941b19efe07442fb8dcf05f606c416e84e91ece09a611285d084cf3dfc31f82671b9e09a42f9862391ba09022f9cf7f087358841fd41cb9efe072c37e86f7087217cc42888ed048117ce7bf88ed047910e636481cb1fa61bf42fb8f7f03a20bec6e784390ba3034c706443991ea3dfa17dcdcf1faa172c7bf8f1d004a206c12280cd1136392c31198ab3041072e7bf81cb04ce373c13482511c961ba47e885f9305a3f2417d80392d1d0bee7ea8f1d048a10d41eb962084d33dfc37c840104a2392c03b962100720912133c2531fae1ba40e6c0d91fa1072e7bf81c9839a3eb20ccc06b17c1012e2a49902804f072446f8f4d00960724013875f11be00ac0e58e0d1e9a3f5478e96f5102e20ec147889f1f863eb41718329054e06620e4c6c9004e1d7c46f81cb1c1a3d347ea81c91e3a253c7e985f70b96188445d889d0b96027c10d88d483931b243af802b0ba23f4c14586f30c7e2bec7e884a515e5009e46f885b004e3d34025c27304363d9c14789590245009e7a688df039638347ea8f1d04865bd4409881d1032217442d80271b9e227c7e182691fae099c725882b1fa210e4b47936705f62c32013cf1d0bae3d34025889f1f863eb413482e31fae072495e82670be63f4c725864910da178401348df9e9a237c787827304363d9c767828f12b3096c43448df9e1e3d344a788df1fa5253e375821b31492526298845a928f151c832493f8a8e4e1a49ec54927b1072e10f81ca917b00ac57e45cf8056301a0e5c1cb1e9a3d9c115889f0b9d072e10f822b314a1bac3768fd51e9a3d9c78e8fd31fa2072c00088bd04ba3f24ac18e4a927301647d544c7898e599c26449378eee14c403d492d8bc64182495ce2d1a590f962538c1e87bf0f7c7e383e51b910f7e1ef83e11b9917462fb85d10c42551ca914929ac4212ccc1449278cce4e8a48bc00d122d24960678e38924759c466484a2922f006c4fe80a4922717e43008776922316d4c5648d98b0e2362487c5f90bc61932367c6cf1b9603446bd4207840e1814b27469d8d3a083a47ec0392bb1231e85e82fe8cf719ec27f959e8f93141c2a787c8918334f469b84d919b922f61ef84348da7175cab689228d9f03640668e488beb3d9c1308fc2832b07ac7d64001800208ac78e4001843e3d9c32c84290896) (ReplayFast.packedGroup 6 0x304c5ee8bf50afa01a41e286ab01ce045c3a4934e87ef00ac297901f180600ac5f080690d562e8c08b85d0811b15c42c4808d07f612b4acf859d0a020fdc1c5875487f71a7404684ed272a407c024851f01f61abc19a928307f51abe046804901f61a742769395203e0ce461f8c6d184e2b3234ec08d09da0ce40249395066a02fc08387352d1a198c345d10914ee5acc22544f182261742276c08d085b16241fbc33500f90b5629581132092079c3b198ea811b15c480f8581011a0b541fb867b095a1074acf859d126613ec27f8501207a05940ae91930f4610b21fbc02b07ee01fc80f80fb09e200ac1fb817500fe023416a8571203e13b433b900b2eb60cfcbc6950b151513b601584ed17b90fde04683f70cee4a743c3807f00562e84357833b09e90fde16a808d0d3a4a743c386b70d1601fc01583f717320c5435746b7811a1a743c3929d0056407c5ca831500fe1abe919870901390fde253935b07ed1a7633b808c8d1701fc276c069005603ec19d84ed26ba2d3a33bc589067601f216ac08d097615c403f8b9f05a9192e1e28069091e433a16ac68b069629041d486ee84731cfc16a408d8ae20234256841d00fe08e417ec3a905010236015901f011a01fc07d82fd09e32f7c5fb8c27152d0bf607d910917f22f846138a98811b023417e84710056407c2788c1517be2e84034811709d201fa278c02b05fa195480f8c1117f22f8425383f709e2218a17ec02b011a15c480f94db097601fc3258c1517ee1e042bd82fc8c9701fc0ba910917f22f842bd80b305fa183c3bd85c9a1122e8a238d39701ca35ac27e43bd8c1a1bd21a1c4d1272e039427e812f1e3502362b88581068619ec256959f0b3a13ec27f8175207a02ec0468471206a0ef449d8790868700ac80f83bd0686304c2e48c1686870ef4015901f0c961e0432a8c0f17be2fdc25383428cab442403f464b982a30445fc846717c10ef6015807f077a30648848c16877b0ef403f4649822e1882311d38526750146028903c84ab159c12a43bd897615c41de41cd8f021d7c03f81cd11f222348de46218a3e03ecc7381448c0f03ec60245f78d3e48ac430886310ca0f8c85388cd290a534a2facb9706222bd22f9c51f01f604d2210c66d0841174628f913b01f6639a11cc4510472114a2e5c02b135116860158a908ad700ac5454565968e0c7c5f644f9862a039a1afc8f111f231144018155029203ec1af8c0489eb5c0c8004411864e0c445d042fd899615a407d82fd029208e43fd87ff108a2224208944706950efe3ee851f01f640b40a487090ff61ffc87b915511120d2c1d484f5218a2e8c1df8b9689eb1f145d244ed981e0c7c5a744e98a3e03ecc73928e84271d7c4a8871300c904a6109993680a7014c0944435886a57445d2435f86be2a4221ac35f0869113ec498735020e3a42226ca990897044ca54443980d22a8221bc1171d0910d61ac8a7a87fb03ec2b783af24ce045c0348b94875f03ecaad918e85fb0ebc89742c185820bf21fdca7516ba309c5b943e3892a605a1efc7ff100a222447d95090e750ef62b480fb0afa1a3c3c18149075f1ffc40288890e750d0e1e2835d0b490cae38494d684d3159486642619dba3af406c8d9684ab15ac056425381a2035c6b241e981aa37820e6c5672dcd072e5ef849b17d9060628e84f880b32654000c0590516016413981cb000207341108f6703d23c6c83f822d1fae3bb40c041e9800201641108f671c9622c40e681cb0002197421b82530be90736143805980b23f5c1a181e880b301647bf8dcf00021b940e641e99b9e392c0668f7e80b33dfc0e58dcf000201647e981e904d2095478d8fd70da22c842b180d301b238347e892b9089e08dc13098ab114e4eccc0f8f1d07ae3f243128b292a9247f41d742fb8226149498742698002072c12a82691fae3dfc6e780591fa607a40698e0d010a113c052803f041d09a6134839284ab3dfc72588b71efe392c0e580010cba181412a824b0d7e0bec7e1405983960cac7eb805906873dfc0009047109901667eb80591c950cae7bf80010726367c1b5832b09d23d9a17dcf6706d60caa0e5c2fb000208840e58f6685f70bec7a68f7f0002091c8238f6685f73d345da8e4b000208843ed42639f7a3f3c1318f5e84d3197430286bf06d64f3a0e4c3df0391099e32e9082809f5714303804f2b7e24da132d0fb0d39098622684c884b3192c29881d084a7181483695ca8493138c5a5421f8056303a0fcc315173907c60158c0883d716143e381c483a342bc73941c99f96372c1f18fc4837b07240de81d083c3027c5d4413f805626ea08fc11f027d077e1d283a70fa107260e48de283a338e40658f7a839337f40688e0a801f003ca4641bd81ae0324724419585ca01d2013c5e53095009634984f48003009c000802504363dfc0ca81f304d2373a0cac027000210dc013802500023f5c0ca8e4b20ba16ccc0441958436016612c8f7e804b0094000824501121b140128f7f048a009c7eb825704b23f0c72582491d9d009678e80250002016410f8e0d004e07dc6e79541018e392a02cc287004e07e47e98fd51fae1b2c32a81f71b9e070c000802b0512301c10f8e0d2b1e54d421483d7118500960138001086e000478e8fd51fae195402c81951fa61b2c0124195804e000483f8e531c96))) (q (ReplayFast.packedGroup 6 0x5d414081af02a205d433b814105d90a060158bed035f5e3419f98a6833b0a04166830f035e06740158bd9013e534c40087e704fe1aba0d7c19d05020b34187867300aa00ac01480130a5a0194c2d83370c8a18b42d08af9051e06bc1418b9b03760fd2187c02b18050bb6015937717bd0b360ce82812c6e0a04077802b005210d434e985b035e03ec5d185f5022e19141768c6a850303bc015802900262fb44d780ac833b03bc02a802b0052087c4d78bfe81df01543af806501de05440148013033a15cc16c828101f6112cbc68315067e46fc16642818056112cbc683150c0d0676077802900261adc88481510056113407d978d062a17d419f8ba305b21d6cba940ef8ebe015403280550056004c0778a95067600ac5469637086905360158a8d02ea40b49bb890d0ad614b485240ef8676053401580ef005218dc844854711c20a048848da4829b03bc02a802908e218da077c02b002640b4389833b17dd015602a810701de01240a6830f005202fcb468339272a410c3558a7502020672187c0ef00aa00a4297874f198a103c4f4419d81861cd41cd819d1c3d0536014805501de0ce405f968d272a01240a68275a4721a2a0a6c75f0e6a041c13a812f8ebe03ec33185351d2103be02a802b005204bc2b6830f01de01fc2d08b4b029a3312077c30f01de015401483e70a5e48dc2b9833c87cf00ac5a88a971ae240b4225833f312646fc800430f825e00a402a8013061e0f9c03f430f8052015405f8013061e0cf2077c75f00fe04bc02a802907fa00ac077923926ee49845a243fd802600a402a802b025e1d7c1f3952114cd0f9e08380fb017e00ac84484f5089e15cc930868d0f5a1c249f48e8b07560ff2097c0550052410c030802b0026172c0978bed0f6e0cf2097c013015a0154009802b168e0c7c01480bf08962a34844882d172d015619a8029208600ac009833b00aa616c310860d0c7e172c4e889a5135a26cc1e283ab0906146c3c0853710c60f9a02ac02b002601545f6802920862fdc209857b06761a743ee807f0f02132c59e853e80ab004c19d802900aa01fc35b80efa0860184015978d08964ddc884833f064e27445f080ef160212f409746b7805644245f7405580fe132c35b801300560cec3ee80292086015421a8a8f237a15ec20993f31109015619d80550c6f00ac81687130c6e2e8a35bc01300560cec5f7910901591aae816978d06c25462331c735020e198a33bc02b0e9919260159377172a18de08b831518d51886014904300c23982303d755172d103e1c592e90dd21dda187c5730d1a1eb49e1960d061e1bb400c800b03120634052823e87eb06ac79c42df85be5dea1f7ceb3048e3afa0d7c52f035e00a202ac0292086018427e9089272e03940c5860500aa0fbc82e878d2a9e066c144872287d718dc43843e98c1a0faa1dfc27f1b7d0d7e3398f088053162403e8335005107369f490ff0ee100a633b802b005230140158029039a181c0098bf10a5e027c3558bcb028a40b45d28be30ffe1c2408b88890c420d2c02f93b507e900a62c4802900f907860158b9b16962f64183806903c10b360158bcb172900a61668013005600a41f480ac85db2c041888ba2805300a401581cd00260efa166c029039a0b34009802b0a5e0d7c0568c0317362f643be882915f219049c9872f0eee0bb425a840f17e50bb6320802b136626dc1768f1317e609cca99435fa172004c9c9802b08da03ec1af8bcb00562e5404f86488beb00ac3ac435f81f61f7401585f524cd0b3638581cc8053073401487530a5e1dcc384902d039a16840158c030ea614bc3b9870900261f741af9096805307343a9852f0ee60b34161802b002600a435b802b0d560fa235bc6ab015900a63a9812505fe14bc3bb8581296e643403d86832b7e150c10285970de611b464b80291939195639e98fa84d3146c13441b3836635b2216ce631d823ba20e6c42d0056073460b878300262fb48ca87fb0ffe200440288890fce19545ef937700fd19562be807f013e15b4265834b0a7e1d041d4842b17ee40a49b497068b871d044388168839b19dc01585c3039a30622e1c6550e7e170a32ac02b002619545f746af80d25c1234ec02b1829166e0158bf889db00ac608443580562a621fbc52f0eed079e89181e68213584c21a409d89e20122046c4e90091004e046809d0ae214bc2cd838b0dfe407cacf8061071e004c216409d8ae20234297859b02ea042401585710a5e165c245959f0dfe407c1fb87871792027438483fd0a5213b481685f717e513b65a7909117fd0ff65ca8b4517b2045c18390c287ef15c429785970916567c80f83f700d213b42fb8bf917320ff45f945f784fe0fea276c6ff1822039c08b84e909d90fee35198d887ef14bc90f8709205a2f62084c1090b1201f2084c1090f3a0232096c901214e44ec5ec4109811a0fdc2b7802b0ae214bc2cb84812b3e1bfc80f812d09da17dc0848be3174a181c294806907f5042680f852f2b3e15c42cb84810dfe04b427685f700561df45ec8bf302122e6a2fbc02b0ea630145f98bd90eee14a4034860d0bed13b601586ff17fd0fee08b94ba825b00ac1fd86ab025a2f8c5d2806907fb045c274412d81f600ac816870907fa4a3c3fd87ff0ee243dc43291550c1a43140968b9487f703ec28f84cb0056) (q (ReplayFast.packedGroup 6 0x141c197441b81023db2208c08112350c86190841088335fdc27a440f810201f21fec0810f990fd60408e8c87e3020446d43e780265a4a1d8c01326c90ebe009896c85b7020416d42d381020b4a168c08105a10cf6040833c869b1e241a643a180265fe21cdc0812c95060e13f8182870f02041c34349854e252a15dc2a705750d0e0408b668677020442c41538026054a02ac0550f290cd64fe84de85870b0c6a6432f89f61dda194c50d12ad0c3e3a8922285db10a4c5d42e781025ba2031c06327710b8e031960a858f004c7e14131894e04c2160c0b308c102462858090805b10ec01641a380263dfa01ec08103460b6c01e823a857f020434b95250c510a564808293a14e469c86d82118efa0204108987685070d744344211a12e5efc19782910e1219b410882c6841f1b7c36e860d0cda083caee824484e347a413842818d420e7213ac0810c6908561718f4c83c31c24140414d81ce4e9c60740818676018e009806301020cd40a640f78d5a6362031c0f70102018c077813281ef00ac07b419d86223d2207bc33501020d7460187830ac603da040c02b0102018c009819d066a30320dfc02b137d06be0158b9c810300ac0ce80810d92004c19a8bfd002600ac4dc89bd0ade15f4265902d0e1e44ec3fd87ff100a43dc9f9888911f60d2cbdf877f085e10cc3a391ce835700ac54d41878ba6061a0cec02b00c6067407a94651809067629291170ac25c9445390db2f7e174c45290f7107a1e042bc82a7033a51940c3c35d239e085499781870e8a1d1cb9840f7b1864be2040c0630026020407b83350056303209bc02b152503de0098081066a173c07b890121c503de0158013214e44ec5fe408180c60cd404080f7026700ac60c40f7866a020492b84ec810300ac04080f58ac243ac45390a70d0a0522031c02b00c502d6397942880c70cd4009806301ee2a4c1ad80132f1a2ff2031c0630eb606bc0d580f5182a274c4e8841b026643ec05a40f58356018c3ad81bf026e43ec07a83b1083602d638480b5205a4834b9f8022816b22944538c45214e4be405a41378ac206ac2bc81af1802132c97c87fb0ffe429c9f98889114e0d2c906842b026e2fb20d5c0f70102078207bc063037e03d627e93971e360392031c01300c606fc6058013173a2bec1888117075e2ff2031c063037e03dc3a78561010243ec07a413b8622564a040c52521d6229c85392f9010103de5808ba31e5a03ec60140f5a1d6229c85392f905362e6c57c849717b1020614d888117fd018e0df81af15fe30543c08013181210445d081170a4a15844e689c91e5a43ac07b80f5114a229c454882f107a429c86d915506aa06ac173832f042a534c948879b02760bbc14a80810ba6018c3a592da837f0cd40df875b035e004c13a828305262ff46058567057e004c5498bfd05ba070c153817901f65e34816844b09e2052419f870906521ffc3f19079107222242818bdb10ae0d2c33582c1101e3972149c293057f06fc141827527160b0c3b8429ba5f2008a141c1af002630240df9871050509d613a829b057d0b363939356857f004c5498c0b03360d6c30a911a8537004c13a81af181226ec31d862f137e451c84481be84eb09d4149c52503c25c9445390a725f21062141c1af182a5cec54b4275837e1d6c1b7812509fa4e2c2a082c12fd207d4161829b21121e3c13a939327760e8c4db8d7d03ad09d60d78275182906fe19a8013037e0a0c384902d17f90a0e0df801317fa06bc604874f20ee2f6c5ce811700d21742140c8e5009109d63c0856321d62294453883d214e436c94794d325221e6c07980990e120afa0dfc335037e43ac45390a72276300a0dfc19b066a43ac45390a7037e44ec1aa8b9a835f00ac0d7413386864e5c37684fd06864e5c07284d11af2550409941af866a06bc009974518150786a348434835f1d7c2b185230b1e229c85392f900fd06761d084cd27e505360158c0a826f4ae4464849317ee5ddc5ef40efa1d6229c85392f9009100a65208048802700a40778013025f26bc02440ef80260ce40148013272a012407780bf2d1a04bc13a86aa825f041c39a839b025e2b3453a945d150903be19a8013826e067401480ef00aa004c85d852f017e1d3c1a4960d278633142b9802b0b0205d4844898902be058c083814d035e12c423583b903c2156407d84d519c2362c1d589a4835f053405f93c30d36130c0d78281013e00ac07c81070902331419f874f017e05143fd8801107a21e443b8283052646049f0866d0f5a5ac466c83f1278d0a0e5cc82832b110a0601580e717fe027c1838436835f00ac5a78b4904fe47ea0a6c49d00562d1c5cb80ad0a3e5294a2b4137833a01540148013026e05d4bad8065067e5e340a6413781de00a405f9089005613d40ce857300aa004c032810701f606bc09b900b1d1e0a04166882d05d90b360738b950c322e82140c02b0c922d4209bc0ef00aa019407d81070026127401480bf211200ac27a819d0ae62384a6c81371a2a38641408283105a02cc5fb428381662e62140c0b3169104de07d80bf211200ac27a87051cfe05243ff9155111204dc8fe8a3a826f2cd409b8b50835f00ac27a8b4717da2e5c38c9232833b0cf4077c33b01de01540148013033a05440ba81af015a0194c538113232a0cfc7ba41af82a2) (ReplayFast.packedGroup 6 0x16ec04e40b581020e2c662409d9246549a046c123011a004c040838f071603bc3458ce9198a1c1413b8f791ede0c74783408d824606740b9809d00ce0234a4387530e1201242b480fb21e6290496688851112043c27b90f711ee651cb1388992522473c568408d824606740b9808d016a1f54566408d8246067404e80b5011a05cc3ea827705062b3a046c0670706016c087808c816b048c1ad8760813b048c0ce81d5016a027429781c6813b02d40ea838d013a570c0338dc71ba60c9c3b540b583aa0e340b9858103720274297874f274a637405a8776813b05cc09d8067013a1f5454241d582e6075414041c784a20a2c0738067071a05cc2c0809d15121a8420084171952374c0e396a51b55071e0e3825b1b42086c6d9441780f6571cb62901f205254ac53e86c30ab910060b98dc71f720df603d95c72d8a40a436142518b020c4469a96a52b25075629782770b023de469196a504a224c420b81d51b7e3e3c03d95c72d8a00e4200901f1c7e02947c680cb1c050a0613b806702e616547bc8dbf064e571cb6293e7150906761be8351033a0da409287530602623402480fb00ce013c6c68f2f059213c20cec35101ea048c26e8281051606745e282770b2b0c447bc419d84ee0672140c0f504ee06746468bc50c42321447788370501067607a8067033a0a0c5e3419d8622371cae1858f033913761a880f502460df41b68cc5213206e413b83f5042a264cc68807b00b10e463a885312f89067638f819d178d0df609183510faa03d413b828310d2322c1aa843317850d460bb812284a3349426e405bad1a1e3c2a9854f2ef61d6c2c283511e3656a4302860900b61b042ca8478816b33141fa80b4824709441be812300260204077840f164a2b6c28c8662824709441be812307220da41b586d10da90a5614a8a5e8dab03bc5938b2514b63894b498b20872b044c1ca880a8ba31a848b1920926dd0df6077837d0da90e568aa85f286fb09441be836b072a146407786d701025a2464485d117051b5e07786d70f9e2b0236bc3271d890e560098394827b04f4578466ba5b229822e9d3bd21da240c52f834314990e5e0338a8917a202bc19385d284a319ac36b8123072e03bc5748b25164e20fc48c808104a23b1475882e104d50e5e36b8123041a0db41cb46d78dae03bc36a46e5881e0e42138c3630d4209c236bc6d71a320cfc13b983287ff0d0c1ff8c8c8daf03bc36b968917851b5e1888ec68dab103c76746d3a8fa323214aca6114c615bc14a807c841b03bc10646d180260e6218ec31d2d910456596811515e10c4e3a183128d9b4234a9546b78d6e3222230c5ab033e118235bc83517891aae5e28e771585198e5048b2289a31344589435786ae198a354ca0917851a2e077807c8cef03d403e467391c201ea335c0131d9d198eb1880488c9300640058189031a1114052868f047918ee3898fd88c6f33a403e462984a23d32310c3551789187e5988a5f0d2a2bb230ad219202a4c5a303c51d0d5117d629696228bd317a456f91db15c517a6c9a8cef30fd174e29590168ba315bc5d5429da03e12ec34785710539045608a8b128b7f17a405e45bd970631c4a7c8c888b43019c06d458f91de0d8c41b93bc8af703d459145799b8a28322b3c5250226455caa6429f82260a7a29fc19b057d14de0088ce4842b3eb410a886889eb030c4038ab4896712cc27a45359152455445390a7114a311407d8113262e627c0a7451986d63462286c039006e0b6a27ad0fb0c7e2342266c88721c511c62db85bd0d7e3a9a138c27122d9116603582a481c309fc05980e0886f5c5c30f8bdc86630cc4122429bab2e3b0a126c2372da61eba0a4c5b51a36106a07acf9902923e6423880f506da3314c15824d009243ac454915511ca519492393a7171d09362388ce901e9078601f80a481eb3e6407a81e101ea158c238824d06720a6c143839907260124083816501f639f4710827f01a22e3444b80e68537158c87588a922aa0a6c5a1925701cd0a6e292956f31722b8a126cf9901ea09340f0c3390d1a07843d7424d81ea0934238843721d6229c85385250ac60a6c5c684a906720a1c3428147294e02645b585750d2e090404a845907524bfc024443781ea093487588a922aa11c42b1829b171a2e443b78ae2853743ac45290f721c643ac45290f70999093609283690ea60c04024833911ca18d438486f10f5e1dc485580270a6245ea0c3c437009103d6238818701ea207c23890eb114a43dc41e85251f32158cab7878306ba2d0487c87bf06d204941458b8f311a3e14148824d0665061e7cc90eb114e436c45290f7107a11c42b1829b171625c45c6877d030e4a4214dd0eb114e429c292847124ae2e4c65d829a89e356fc3b844df8d6a1ac4775414988e243ac45390a70ac6137c0a441878f3651940c344df80565dba268c6970f5d1336a0e8b88892f0d8c99e4483a74e01fa238c08101de16244ca43218e122394032428d9f5a0c8428c426583360a340408641079257ac4ed85b30ea206541328007043208ea0d2c0810b560694230c6892a4d113e193831515dd113613b8f7888970db41c944378c4a429c0a785bf0695094645a8250852b1e0414a932c88670db427e88b301c910ae07982da864b01ec00041298d9204a20fcc32503f10cd619a90f0865f))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c10381a504d62e3c53b8ce928fa2e4a135c05b050e06e410381a50286087456695210091087602d82870372004c1c9833f1ae20122103c1b90286016c143820716822e3c18a821d14ee05cc1f38eb904fe2e2a10ec31506ad081e103801307260e6419f8173150e2b3407c81171df9081e009811307260cfc893880b22aa03e414f95630e2e316480f8c3e83ab03e4295831f0c2906e63458ce90d16050c02d81b9011a03bc3558b848373050c0dc81d506da1c140778bc51912188410e41d581de1adc56141b9828603bc5c241a5802605cc3e64193906208620a1c1b90326004c02d8287040e066c0a183832cbe6434113968b034a0a7417181919e960864ba8414380b60a1c0c981b9040e09ac0cd801307260dac11383f50af209442978215223a1c9c0a182d11e9660640c886610c265d420c8c05b0336004c2c08287320e08f47198ff50fda02543fb414380b60a1c0c980130372081c0cd8393044e094439383f504d60dac2bc852f042a4474935858105e20a647ce800f02865b140ea9907047a54ac3f680950ae2156466881911a45075633081d484a3016c143819b2d1614ec173966d1e5e407c128426b82e60ff201ec19b050e0b6c04e8f4b14865d3401e9695320d09469a0969e844f0b6c1698a4305ea0bcc17880370589081e0dc81930b1218da0dcc05b0372066c0c98013050e580c1c98173040e089c7978377046f0a1c3a7949305ca4d02113c2872c0605cc0098393033610441bb819580120044143874f032a524a103c1930372052602d819b02920a1cb27833b1e5e524c9a080370c86407c02d819b050e0e1c2d6966d083506e60c98589037201f20ebc2a12d621c0c3b941b9809206e44d781928373064c02d828700260e640b9839306ee064c009805b050e0e641c981b92086514408387350092075c10396bd2c49081e00982870c8612f437e9545040e08dc0de41d7802615c4347934b09761bf4329979f083e1124a9381d7301a1b3a0dcc01307321cd40248393067e05cc12881b9203e1a1c3898f93044e3eea0dcc63b0371094639a871d0091086ea74913f05d1085631797ca84272cdc7d64211971a29e4c8e8b6a83732e245ae8c9b14e9067e1d283a3080901be03783ce8327064c0cf805b050e06e404682750d1506e60778193033e016c0bb8519158a1a2c0cd8210833f016c0c980ef033e06e4046819b1d02084634282108373016c0cf8287041902361b6808c833f067c077819300b606e4046807c837303bc1b6807c833f064c02d819f0c8208520cfc0ef0326016c143817703720ddca7380bf0e9e0e649e182e5042606240cf823504660854c0681c11b46030c6e2846f2802116c22a84d50aee4a1c23942158eda1dc2109c1771d8e3afc757811505520aea0dcc287011a1b920c9c1b900b6066cb08833f042203cc0c94211999604ac148870905a508360bb960283270b440c982da83ab08ec309952a83271c24148819283731a2c67480ef125e1aa45048117060e16f2091c27f01cd045613f8b80816b09d40bb409d85b603b4169408dac22331202dc123011a027402d80b502e6298408a8383166651f459786ff0e162c443598b06822b2cac64d8b07203e345a05ac08d00b603bc592405b813a02d43c28123016a05cc04e805b0706023414580132cbe0cfc2c4856f052a17a40aa8809214e469c86d82110b722cc205ac09d00b602341a880f506d2185c3538ada80b70234091809d016a016c0b980132b7619c452e872114c5016e0b9836b2d1a151c02d82df2ef6140c17b8597236a004c7e188951e9902d604e808d02460d4407a8433081e2c9c07a8250813b02340918115016a2bbc0778b25002605ccb2f8a61067e045c893880d0fce027459987490d2a1a6c05793a1162a49bc33d8b072afe2c4204eca6112aa254c1459043018602bc04e8e47089e2cba09ed0c122dd02d608a828b011a048c05a801302e6597c19f856f027a06e45788a4f02aa61fc404829315a506e608a808d024602d40b980132cbe04f419f811703721bfc385807b03aa298c52a8a5310961d24313849b0e1a295a0ead0ed224e2c4c58497c3271d04f6009904302790276009874f0a5e4e9404e8776827b030cadc8e4a816b04540468123016a04f45748af101ea293cad09104827b048c0468115016a0a2c0ea80f5081e2c9c1358fad05c218a2097d32d0686240a05ac28b01de0834574836d089602d456c857a822b023408a8aef1656048c0978b330e9204f459281730cd504f62b180f509524d4c530412f811a04545778b2b024604bc05a83550db104be046811515de048c597812f02e629842278356825f023408a8aef16562c9407a84a90a4650845304115825e048c10d8173011a045409e8a4e822b086c091808d025e05cc00995a1022a1b6452e4115a1da0454596901f19362c220dcd5a10372297c5318a090ba506e608b912721da17a44058343166104be091821b011a04bc0b980130372293c42080e6837305cc00981b9071a3dfc13f8a5d04262ca20dcc1b9072609cc10a421b811a048c0bb80f515d2086c2078b2704a31da4141421b824605dc1b6821b016a55da10dc12302ee045c04680f516460c548cb804883ab023410641c78ad203ec52092cd195a22120ced3a50e12004c09dcea30091027685884312516) (ReplayFast.packedGroup 6 0x3d45c3413b8032002c052844482230e4cb40828703f607746a840b587ea561a014c19100b6044495a819d02e600a409d828b050e0e3405a8acf158e297c1ae86a100ce3f7c1be8dd2816b071c05a8c908277016c0c88111256a06740b98339005204ec0c39261043a10e403d944914bd061e5678573158e09fc19690e30d86240448288e1030e1f9c55084c5155104ee02d819d0672044401481b9038e1a343d787090275071e0898573015e50e4a2187e11012204448490e30f0621f463488e1030e30e4abf8c568373016c19c8393067e4ad40aa88090c4a02d40dc8c90816b326c2a88c41203e316a014c05b022206740c881730ae64ad4014828b050e0e3405a81c703aa3ec41938a5d267a1d9c36188e114a507560b995bb00ce083419384012b8e5b141368e46838f2b2c531820d0ce613d205ac05b0322044495a819d02e600a41458287185256ec103402980b60ce4088819d032205cc95a81c7043a00a405a857306720e4c19f81d504222a7c997823912022abc0c386b3154d061e34b84ad030d084619c88530725075639f901f11c21b0c1968aaf0c4e2a9a05ac05b067204440ce8191072608740b992b510a62b2a014d47d00b6067419c8111256a071c10e821106720e4c19f8155101645544048625022602bc0ea8227171a30f40cd80290169089e64d991d16c214fc611421180b6064408892b5033a05cc19c81c7043a15cc80f88e101861b0c19c8393067e05544048625256a02bc0ea8e3f042224840cd80291c620bc4169421d8d1a0ebc02a84610f5e1e24107c19b0e6d071e02d8339033a06440b981c70d1a0ebc93087af0f1601ec02487092a4e0b3c07d90f310963632106c0673221071e02d83390322044495a819d02e60e4c19f8573038e081c52e8a630ece1a8413f820d14a5081e0aa88090c4a081ca3e8b2c840f524419c8551005213420e3c327089906760d2819d02220da4bf4805b30fa049495a833901ea322c51c8c830d420d7487189010c4a00a43d78fdf2d52099c180419d840e04440d2836900b661f495a8339033a321c1ae8783265a240431281c700fa00a401e41c796420c9c7d8419d8222069410383692fd2016c09292b5033a3cfc0e3853304fe0ce4c3e82870336087410786a106ba3e0a10ed08b0d7e1a0411e420f867228fc80499070132012401e814f206200a20e3c111034a016c1b4987d256a071ca44835d21c64cf44808dd70c4a417c0148fdd0eca3f820e3c05b022206941b4987d040e04942c392b506722c9c03383270c36371c03d8d351f6a567420192ac833b04441038636824749b4aae411183220674088812302e62a140c8817300b60ce40e38a8906ee0d741c98fb1050e0c9c52741c7832205cc02d88e3074229f438481c6824704440ce8123150a03d45e141238222069402d982b032a1cfc19c80f5239e2404312812303731a3401487ae82473a0419c81230b31065607a8bc680531c240144111837206740c8805b022205cc0ca820f159e2b1c1138307062229d452f83772c21083e02d83391875083647097bc822306e40c8805b067205dc08880f51916083434687af0e1243144808625005108366458339190645b413f86a1120624148ad87e7119e23bc591828700fa066c15f820f0942314a088c19102ee06e402d8339062a081c10683150322087411b8363022108de18a8227a83e0e34c45421d862a321c13f90871ef20a1c593420d85161a34c3e8f790f5e05943848e47019a4cca103c19101ea05da0dcc19d0322016cc15882311c60e340d983a10e1206e455481c7950601220dcc31526663de406980cd1c0e391c10296ac8367064402d982b02ed06760ce815100b60ce40d9837730fa039c1c9828703720d945e841b982a251f41cb8af0833b054402d8339033a06cc1bb876b30fa0e4c7d8828706222ca459886a10c3d06ce02d81b307421c248798048833b05440ce837715b106ce0a881a582ee06420cec19100b605440bb956b074106561bb987c825f106c2da85c104b1044609781108323173402d415991ce0f9461a849b18a105260348da8828702bc1b38e4c816b10ac8b7408dae2606cc06680d31bcd016e02d8287028605640408149011a02d40d29487321a58449358709067e0dac0248ea315a22b2455187830d4201a40e340b5811a016c0ac8287016902360a4815900b60a1c04686d102e658441bb819b032a10447978236811b03bc0a4805b02b2066c0a18287178a045c342808d191a1e0c1ac874904ca321435087c3120645548b78c370c8a0e44b27408d850e0234106414982b2016c143819d029258441b581b9010211840cd8227053a0b8cb4581908373016c0a48159010258440ce819b050e0944113414982b205240cec19d00b605640a1828701de322413a961115860dac369419d80b605640a182872c0658440bb833f01de0db464483ff178904be3c1812e816b02d4b0141598286016c14381b90026081c368817307260cfc10e8a77033a09acc86926b171605645af426b94ee0cfc0aa8b4110222424aa5419d8372016c14382070da205cc0a1821d033a29da10ec1b900b60a1c10386d102e6004c0a1826b321a49ac07c821d15922a8c034827f1b6e4aac73d426b8372016c14382070da205cc29780130286075c10e9121150d081e0dc814300b6)) (q (ReplayFast.packedGroup 6 0x19e006818d28f1009e0158b4c802b00343d780270ae614bc2fd400d8056003400a800113a5005600a806700fe1c4c00089ce802b019c000800d0b8216bc399833d1fb1003603380150056003451c80ef139d00360158015001a043c00081bf123e275c030c8bf003f50e44524015821e00540068578802b01b4006c001021e03d40df8061001a007c01589b7020a0052030c06124c212c4238401581f600ac009800d002a269c03a80691b09043e000802b0f0e043c4d5857502421a5c4ff412180c2160c0df80f5289d043e01589b7021e019c03083a3001a007c0908123037e03d40828179064210b2091c57311c104864e38067139e0e8c2db85af0c8e48b44d3410f805601841d183a713fa065c4d589171c26269a036c061096a25fa033c00100da06fc006801500ce048403a800100c20e8c37f84b50056269c4d595e7029101b607a80670242000403689a7094a01a42c4800d002a01d4030817d1b2612bc352406d80da1b1c087406d800201b401589d680db16240338121000201842e085c5074a16bca1e831700da6114699802b0d49043e087858900ce048c0068015024201d403083a3024e5ff4af28d7f13d9049e006801500ce048403a80010b8217142d78a4b13d60c5cb5c806d1a666112091c06107460e947a2943d1495043e015810e824301841d186e0821f043c00080f5123d043e29280670002043c4e989fd136e26ac29a964c821f14941a997b12bbe241c3df869b1d4e01b424080a71b6a1642033c00100ce00ac6f54067802a00340878073000200ac4e3894300ce0482087c00100c2160c00684d3074a0054091805f00ea14c4322819f090212c40df87bd0a4a16344549155026a043c08b85150ea600ac4c14123800200ac4e3890b024304840df87bd01ea159c48f4121800201841d1800d003e5c1c08289a71b0e129caf384ad1b1104561d484408223146c08b80fb00d252ea05ad7a7201e055a046c02b17d1017601589c280b700ac4ad4053892a123c5ee404f80562502024c2b71dd100f631290a7029e5d9c1a54029aaca055200dc37f2ec500261ca81548003016c0148191067200042c0852f00121d4cc8c948706f61ddc392801b05160e34088401b80520004297805b00120dec2b9931b0672006c3248f35096a01840a9401b80b600a419c839300020024a4387250e126464083852f0ea61ddc024837b256a06440b985730b0215e400d821300ba048c1c882150bfe01ec17f8127024216fc046824d308e3b4456e8a4d0aa22b5a00dc18f05e60774187812280130644000817300b600a400d828b071a208c2bc80b5005200040c8817300360a2c02d838d104615e414385730a5e0ce408381d700920d3402787090e56002402e81230ea20e443bb90610bfa00f402987b3044204bc1ae81150609014e2a9854b08fe368c029403d807a04be8798a7880bb43cc48a400986922bac00495e8809f0a2c0c8817300b60e344118579005214bc19c87710f5e1dcca398681045a01748a9401b8a5e016c2b9833907260ddc47193c50742599420393c7027650ca000c05b0052064419c801b0ea604bc143838d02ee0494180804f0001050ea39917a825f006c02d8191067218d40bb401b80b600a400d828b050e050c396960f28ea0b5c3498681045a04ba0a1c19100360e3414381b300b600a419c81a5020e050cb58832525c60e440dd8349030e0d747a780f50f55050e3b887af1b3e5754110822d0436061c1ae8f4f022b3f7c12f8f6880bb59ec10d8915028625f201ec35d0d223f7a00dc1b300b6064419c839306ee059401e868d00ba006c48b851700d9017602d8339005206440d9839306ee059401e864902b21204c398049020e1a343d796b10426061c08a81950f66151402e84c109be1bdc23f864107e6023412681e515b655c4569405db0e61a3419c8393067e43ec259863f0e7a5c2437b86670d3644d412087c10bde0264482890723121f9c8a0805f00b90656395878b24da356c1c886f70d6a13020acc68d0f5e61cc37c81df1d2e1bf477586410cce128a08ac3390d1a1ebc395987307260cfc8788575129a27f419a877b0aa61e2c93686531ab6549c79a84810dee252434d8605127e026412695fb00be1efc48289070fce450402ec0db200602cc5b7403d832206cc02d802906720e4c1bb8165141a017409d81150e5a583ca3a82b90d261a046cf915303da00f492695d50a6205641c4411580b60ce402e813b032206cc014839306ee05945068107009204540ca86930d021e948a987730a62607c0db419580b606cc19c839306ee0124083805d0f5e1c24b58821301ea2a0c5b2411580b600a40d9833907260ddc0c88115020e017409d8165141a058ca7381950d261a040ce981f09920e440e8419d8092041c506819d215e0e440dbc15902710676506877105721ec42fd8d9f24da14c4b2a85ff039a306c7a9861c832b28343d787b30e565ac42a7855324da084c1c8830f099213fc23c86c30d22306c7f74115832a061c183861080bb06440d9805b00520ce41c9837702ca28340b194e7067e15d434b89992a721ebc083854f0ef6154c3c587890e565ac402482132a4e4b8c0c485c707220c3c22d84ff0cae114404c824d308e12040db84c700ba1a6c02f81870f7e241448387e72282038c8018114830f) (q (ReplayFast.packedGroup 6 0x1f2030c02b16a2018414fc0f514cd0186015829f00c22d5214fc02b0a464c545a380272ee6267c5a9429d8abe6222128c78f04a104662d581188427142c109429b8512118214cc48f08b1038624a80e0852f18bc32f420d831a083210dc01304350a561fa805a85270b5c02d428b8736016a0c7c18f0e02054a0efc52d03bd09862b685c284a71804488417789120eac0bb80d3019a0fac21f40b5816e02d20bbc797019209a20b9c06917ad01b6036901f02ee05cc009828900f6094a036c06d0539094e6e78221805611b20b9c17329b5073e0158bde80a310742b88050833300042cd4177a9b6035e000817480db00ac06b857123361bfc0008bdf20862fdc24784bb18021a3c8ba850129b6004c325871b075201b43e580b302ca392206bc6ff097601fc2b8919b20860ec4000868f0e3644245f08bf90c9602cc1d4860f00da1722014c029208619da067c10716962d1c5a284e301f6126c74f40cb81f63ab2014c4b50052015e2b880010e3500a600084850056410c0ba88ad00fe015c34e8c17152e2fb412a8367013e03ec0144057805600040ba88ad096a121402b904301ae032c38d859f0a8a5d92065c17500fe023cb1d972f1eb25b1486e83bb01961c4c0bb8221019e43cc54640cf819e0af20bbc5b1039e0a1a06bc28901ae023cb9796c509d61cd4c49826081af18e4a9681770332377c06b8e2283330344c1d4057800212d402b86eb050a1c6c047854529f5015e25a90430026015c0cc808f2c760cc46cf8294833312d40cc829308f1066625a84ff02ea167a067c1cb093615ac8ed8be281972f845f78da5160206646d4405780ae12d48218589031a032c1298039019e0a2c814890e8517408c29b838084a7089425a80bc819f05d445640cb833601f205ec0cf1bb2094c0654057896a023c05e805705150a56a7d82938a8a1c6a145d34d3011032e0658d7481b312d414240cf819e0362090c1211bd10a1e579849b15e90a1623e847b09fe516a141c203051d094e1298d2f1bb10a0607a8c0884a734bc129420d8bf2083213ac319061209ce07a8b9c82430a9c18d812084db004c0bf407583860a3a028c0510c4601d2028c04d00a109ae62288a5101a21fcb3a84e72e31099ea87802684cb0a6c76342518b0a40d49e1423799ea33cc1558cd283d3161c128414d810219da065c0d1019635a2067c0cf029903666f280d903d108d60978235004e1e9c1088d588047000426c802b00462ff20ebc25f1de905de75d8df30192389a013c081002605dc0008026832f065c2a987f282ef51a40bb419f8e9e016c9e292c3148e075c34d8b49168e12fc5a2417781ea0004040802b14cd05366978de5018e37fa095c02b15f5046e2ea906e823316cc20f819e81ff080437e40fd805603d460540a98002000e015823701522a549258002815300ac07a8003844e099c000824d000608dc276877d0ad215c42be80fb01520f7c94740a98a3e03ec2658481095a12dc5fa8bdd078a0964073806901f64424095928f09d2303c38487ff0a5e0fa43f140038002093411382670ae208dc2be801301fe087c054814d17ba000c256823917e9000e11b873f0ad203f40778f3f05ba03ec214857d00ba000c3c18a9502320494a5788bd023620140a780990d2e066c1db80950485053611b857d01fe02a410f873f0ad203f40778f3f01f615c402e9293096e05d40928783023252bc45e811b100a053c04c86970b4e00341e686310d86182a08dc7830ad215f4484888f0e764cbc34c8176823315a43f887df0c4a1a5c39d40ffac1a12dc1328bdc8153039c08b84cb043e053427c87ef0fbe15fc14288eb07520f0c920860d07b22f7429684b70809000e0a8873f0ad227144e084cb0afa0d143c191dd274250e446b9659023604643fd80a9120203fc8d3886f0fae000c41387d90b46196c14b833284cf00041268227046e099c276802b17d601f4135821f0e7e15f43c1803d2d0d09ae2be872d3232040c073877b218a00f448042678002093412a802b000208dc5f5809f01f6147c3be84cb0afa534c47f87fb100a211447d842f1065099607d852f04ca2fd4acf8bcb17d5099603480fb0a3e132c24783c504b2039c3a987730e1229044458867224648aa12cc57d0e92045c8a7916e84a30494956424d80562ffa11bc02b1825089e00085ce843b122431384f30b49086e2b987b4842713fc288850f0d0508460408106841b199c0a9400d801a0eca103c00d2b0907ee00688c683db003446c41e5801a0c2a0efc00d07d90096006802483af00344b541d5801a0ca20e8c00d1b150736006867c838f0034a1441bf801a21520ddc00d27ed06b600681ac83730034a3b41b7801a42f20d9c00d27750696006879e833f00347df419d801a50020cac00d25150646006911c830f00348cf417d801a451a0bbc00d0cfd0566006900882a700342e34021801a00820a4c2b1227e356209fc2a700f904ee18d8ed4826b00ac546412f80020cf2090c97506f22bfa024cec700923aba081c0132259016e000802b12b6016c2c48189003a002c0c78525020603e407a8563123a05e472b8e55055244e202dc05b0241049e3ad818b031e0dbc092830280b7000402d8189031e002c00e81030026608a090c001027d03be00080ee821f16a4ab940ef80562d3a036c5472a85) (ReplayFast.packedGroup 6 0x4ec75b4101845207cc0a48f3d04ba38fc12d8f8502023afa0a4c24703e6024c125824f1c623acc080c001002634ca049c12f0002009c040801302f205343c38633029204049e18092820304bc0bc8081029a18cc0a485870446009c36283dd03820404717414d829a05e60408107002600040bc82668293088c04096b1004e02040a441c1804e34ac68882af19d5054e1668152837f07ec01b820a836315c42ce41978a5e085205ac0b5032d069601382c92109067e10c86c529ed061e96f88c482fb0044aa7811e82cf12b40288dd8812700ac33b80f505024e2c0d782752b35022e0458093047d058e0158c00821f00ac5f641018f521e8404a81c481f300145a9801318061cd4c498101020e3a62077c35d182d033e2c08d048127024c6dc40b59ab2009a058d5390d2e24fa04bc02b0f31023e80f93d724f9014e0298bf5094e2f5a044c65d030d020e3a997750a86238202ec3670169016e25e82208087608c168806080672fec2448bf080331d4c1fb400b897a5eba003c0f515f50016000852f0e9e001407c828f033e002c003803327861ae49d286bb0322567c0098cd50eee063c32283b90086006401580ce80871d3c297800b000a03e414780332786001c66a959f0eee19149d286b90d7606440e88237031e067c3848481008600ac5a380ef168a2d4c5a5809f06bd010e0098019820e608a003c005001603e42978013051e001c2b981be800f03e4297800b000a0a3c01993c30162043c84c93a50e9e004c2c2804302ea001c0b180190a8615c4041851512261ce41ea903b0336081412140438a5e167ca0881d280671d3c3c6878f03661dda003c52f000a001c9d2800b01f21d3c009858521324f0c0b1815f021e02c4bcc8043065e5e3cbf7820d1cca0b4471982428033001407c828f0e9e14bca0840078e9e15043bb4005a74a002c07c852f0026069400285430a8e15c49e180070e4e1cbc0ce93070e9e16143bb8927036200641204007800a151c9e181a5274a004c019805b2ce2128c00386c480b714bc3a78033011e00140d282370a8e4f0c12990990a8603e4009858500b6090481d805d0111023ec068776811302f42c981c080bb11d4047816680b714bc3a78777006607d40028571006600fc0528085002608947694033834a00142a38249278500160d28013000a4c1c0d28013000a08f4122808927861e3c10c40058a5e1d3c3bb93a50bda001481f852f0b2e0694000800b01f2004c2c281c7006618bc32281e502fa016c120803f0116025c261844700ba156204bd59f0149016e493846b03d500ce02d93a50bda002c2978597034a08dc07c874f00265f4426785b503ca19bc49380332051016e9d2800b0bda1c9c009852f0002069481f8005012e054c0e385f900b605d204bc1c704a201760af8174800b069411b93a5001603e400987c930b6177c04b97ef00ba066c002892c8493004c98342378026213a0d2c1a503a314bc3a78ef9274a002c07c959f066e1c940e841a5846e14bc041903f0e9e3be4000800b0b0a1ddc0d2824902fa53bc0b18174849314bc3a7877701f24f0c85a8e5a810703e42a38083278508de29793a500161f244898cc683cf21fc234410b952a58c4126405d8cce197411e405b8b0a058ca9394ef0bc6079200cd5591da5002e07c852f0026016c00c901f1792002a00cc01900b62f24297939501f20174009800b2b3e00ac4d285f71359006602d8bc901f21d3c2978013000200ac005959f0215002e0c681890016006419b897283bb00ac4e8410b935a24740f389a481f3042c07c419580562122085c52f052a065207cc01312c60182023c8a50539010e1148d40800b001402384d509ae35040098081004e0004151810b02fe08da016c27b04fe3042011c3151745001614f8249000a603401182231a3a0b2c02183d70059008e002980d09aa141c27d80230bda3a22011c043000a603428384fb0eea230403f40058002010c0ee8249054e004c11a8023054e009c02184fb0a0a102c2f184d50e6e19140d3800501f10a9e021892a83bb350409dc013056500b611a8001004e135426b833d05461e4c15382ab0562196401640f98a0e14240ee80f9027656fc17f40f981f2336a159c00102fd0ac66558cbf056632c2155cce71abe0acc69442a79aaa33841598d26854300041474023995e33ec67b843b00450a7e0408d40804733dc67f802319a509261198d40833f07fc3bb419785b60ba4030c001005609245a6829f005609245a68525004e016c089806116aa510c4068c4510fe2294b26972513ee2d1c5a9833516910186a06802b04922d34030819f16a6158446492b9168a124c0cb8b48849300ac0368b4700c209245a4870b168a126c25a8b4b013e041c07d80cf27b637b2124c02b00da2d1c04f845d091202cc12484bd1696041c07d8e1d2ab237b2124c0b3005601b41538b4680c300ac1248a6705422d240598061169a01b45a38489013e0d3c4cd87e110e2017c06f816904ee0ea456a8b4b07b6138a124c02b05422d240598061169a01b45a3824924c20a9e5a2814b00d23c044414249805601845a682a1169202cc0368b4716a2009c5a982c116aa18cc12484191c8509260158061169a0a845a4806d168e2d4c04f8489004e1e04aac8e0b196612f41248260854300ac0308b4d2086)))) (q (q (ReplayFast.packedGroup 6 0x48d45ec412b800200bc00281cf22122f6205fc573029102c6000976917b10166000812d2189013e5ea8099075202c2017c001005e5dac2b540238002008a003c02b0002013c0038a5128d204aa027c001031200ac0278af7096a0164385846d00f602fc6ec4059800200ac57c80591602442457f404f800200ac57c8001031200ac0368af50912013c02c8b010ab61df432880fb0ff605120c4c001031214b402c804f117a00ac580901f15ea156c25083d10e222bda0c4c0010056062457b818d03290626000802b15e6069c0274059800200ac027805915e611b403d8529034a2bdc1e281ad117a119c57f8ca715f203ec6c682590312041a0d6c0010056069457b805915e611b40368af50ab609a457c41a7800200ac2fb816f01662bf4441806d0fd6156c7a041a5800200ac02c8af3031a06540368af526ee2be20cac001005602fc03d846d117a0a3c13f8dba831b000403d802b08da12d445e828f077d02fe0008af3094e0a1c0368afc80b3048c000802b24c222f457b8495009e1a7c3dc805915ea12dc045c001051e09fc3618f8a80b310a4000804f00562bdc34f855b0d921ee4147827f0d8602cc70095591c79013e000802b160600140c6804f0c9e2bfc21b822100f6022a027c00100560634579805915ea2c0c0028aff009e410c57b80bf035a2c042ad8194817f00040158b03017e0ebc000802b00b2156c581904315ee06345798af5000a2bfc580819584fa2be20c6c0010056016457a8b03031a2c042b9823724c2238433688bd133a2bda0c6c00100562c0c0028aff22122be202cd01f000200ac58180010056001457f806d086e193c02c4189b2320622048c947012100d601a8039023103f600080fc805f0004017406b80d6009a024c0d5004e0f84024418b80022a045ce91e517850626000802b15c9023600080f50119061e0008374800706240c6800282ff00041b8417d9b8211e20bcc77d00b9004e00981c88087004c021416b80260f02058c013016103a600980e8829b004c7b9414980265b8200ac0130029050e009829a8277004ca79412f80260cc2090c01304c5047e00981bc80ef004c03b411b8026090208cc0130489040e00997728203004cb5a40ed8026549a075c013047503960098e0881ab004c7e440d380261eca068c0131a75033e0098242819b004c11e40c9802634e2063c0131941023e0098d3e8117004c6e640758026372a02cc0131fa500be07a8bda8023004c7e1400380261a5c03b80c500da090c3d7808f203e00449eb8001000610a4009823d0d8600043c980590142031c017808b0bb6231440a80751269031e0098f270d963c940a181d6818b004c00089948143004c7eb405980263d9a008c0130d2e090c00880a30209004600986970486004402c808f0f5d0166063805901d6007426b80110b0204640008697046e1624076817500fa004c34b8237000201b4121823d051e028c0508457018a06ec29681e8818f016400080110d2e08dc1b9882502e901660098697048605f40088237000203b40634011802601dc00980ed00221a5c12180a10002032402c80c102fe047a02cc01300021a5c12180a101da03ac064823d003a135c2c38119066a004c076801d051e1ebc0bf816b06e601640fb8203037e1d740dd867680b3004c02c40c9802600040bd80c786ea3ad2062c0c5052a06da062c72d051e000c06282ff0eba06ec06382f9067e00ac4ea87671349031e01589ca818b062c0da81ba80b7410c00080c5002601b4aac8e0d00b6031c38a804d1b9e034c06640c780260a24120405b802601b4aac8e0d00b6333c6e7405b8026035402d8fd0818b004c06280050002392c07280c90026031c066c2891efd0326009828c818f004c03680cd019203446e78e0d1fa212f433240c58026410c00080c3032a392a049d01f0cf62f3c6eb80c48117004c7ea40818f0e42e4081404980263f42018c0130f5d009e6e78013800209b409780271bea00c46cc8013018e38a2009c793004e37d400980311b3208a40698ebe802708d477280311b32024c75b80271bea040475780491dce004c21485db118a2054b7a81c31e365d82009c0311b32009c6fa80131aee035476f404984be3acc83f8ee303c61b2c33a40278002004c0bf8211046642140134031804e02040008049024200c4136907104c900c60188001019d00c6013812115d6356411a8049012602040188f5d1a6a3c647db8659209604bc00887a10276070c9504031846a048401380311e4e0ad475440318002052419e81211cde01241178f051a22024c77d80271ab22bac11a80350f261ea43d082c30116029421484491e4200c42ea811b118a414412583ad1c560f5c9be41498242009c6ac8049045e024c15a8e7d1cea33ac0ec8659025e1e8409dc5d7004e04845758d59046a012411780350f261ea4161808b014a10a42248679005e061a067c587019d048611980498002012404980811bf6381c09d82290072603470182471bf207ccb388771024104ee0248e07004e02046fb82b5055237bc6ae8e048203024c09d404980020404013804904da0992024c001002605fc0248101034901260008101004e09b4024413b846a08fa080c149045200e40408101034e04ec2d495c507dd05260498039020208a47ab80c92d1e38da080c0930202) (q (ReplayFast.packedGroup 6 0x109406f820103fe078405e40df8bc6193448785fd08f9036e25a931908f1010eaa0811a8053010c8cd84b5263600a404a85e320ea066c32640438086466c007811b03fe01ec05ac0010442009a021c06d007e5602007c0df001e010c37184b501b5010e00786e3096a151423b83d30ae649bc07093410402010c05a40e1801e1b8c937807a808719041008daf0085037e25a800f0dc649bc14285dd0b2e13fc9a680df009a01ec9a0862b040202d40c7804281bf12d400786e301b749bc017806d0bce0122007c4b500da003c86e802f0bce004a05fc8af0412001a007c00f0d1202fa007c4b500da1a24a6480db001e01ec14486fb0d8a03aa06dc68900da12d4a64822d00724df408f40bf80da53243324067896a01b437e80670be25324144807a80cf01b4990803b20524c1402680cf00ce027401440ab83360b6a051c1910fc5005e015801681231d6c092929a810f407c028c02f094e014202ec563010d014e05b805d2bf24e8429e880d09e6079a00bc001002e02fc1408a970122014c254849f094a087c051802f2eee305c9cf8c45114a400c0b140538002005c1408a97017e014c0008091002e0a040bd80ab014612ac76f40ab8002005c1408a97017e02bc63340918002005c1408a97015e05ec05f81010186124c0558e270d46087c04884b901464804135825702ad0246000801705022a5c05f8053994600ba00bc00100a6087c1cf80db002e040405986a304de028c0818c170d860f8c3f088cb01c2037c8b186dd00be0264306866d012217dc01740918ae214b425b840d1c9e24f404841038002014c10f8017020209bc0518103152e407c01241038002014c10f8017020209bc051901f01cb326401740178002040c0ba80db002e407c028c4ad005e0144bea40178002014c10f80e5182e0e7c051809f002e00bc35792550fc1005e051809f01b612c400b40ef8962408481184230d7e17e459f40e581b6040c012901f0146027c8148001004a407c1e584b10a5a60d40b281611972383c94d875b06aa2e8206dc00100a6087c25084a70146023e80f802e80a70004081806d0146027c0478a9700a624ccc59869c811f000403680a3013e15b407280ef0202104c06d802524c2023c34e40db81de036c08040ef822200040778ba12086305c072806d0146027c2c4852d24c21a7409f915d0b1e2d444808007051221cc32194cf033601c409781152849039600080ef1742040c03680a3013e120424481cb0202410c60b8363079614b4036902902ca60d40724111800201b4051802f26ee058a087c0b3030a35ca077c001021a01b4051809f01b6040425a80ef0396005a077c103021a036c080806d0146027c000810d079614b425a806d20520594c1a80ef1c210436012919b0a8e422206dc00100da028c24480b308ba027c60b95db2a66600c13b87e110e2001c09580db02d200bc02f83a907b5040e086810302010436000810d014601b494984ad043e00bc02884a722f10436000809f021a12d40b182ed275e00ba086c001013e10a410f84a1021a14b4b0a84b1079615146f9983508f1043604f8001005e10a46fa816327b65402081c0010206028c0369293043e0e7c1fd802e820700040b1856904de087c9d7802f00ea05dca998c16820300040158bf6817f00040f840a38002043a029c00100da2fb42b684b5097a2fdc01780531801005e0008e151802005c09c408fa9a6251402d4075800200940ba8001208601b40028025005e01d454b8a8d0f762a3c54880bf04fa2a6203ac001208601b4017807517ca2fcc04f83ab05da3b5cb998df480eb0004036849d000a00bc03a8c0100a62fb203ac2d5005d014e04f834f075621c4b6840258002000c015804b005e009400080c5000a000c015804b182a023c608802f00a60494a138ba280a7012c00080c5000a000c0158c15005e023c608861900d2129ca138ba306de1d6c2458dd900f600b4277404b8002023c01580c5000a00bc2b780650202012c0888ba0809700040628005011e01940158101043e15bc3c0812506de282c47c95070f362fb4336848b05fa0004017927d08aa012c02980a302e201a49be80748203001406ad10900c9023e01580c5000a00bc82180d5000201fc047910917ed023e000878100da01fc047910917d9023e04783ab04c1035600080c500da00ac001802f004b2fbc9bb8c0280070354001802b004a01dc046402580025334214810109923f9407a886a800700ac002807f01aa00bc001802500ee000402985730f0e161401784c326c2167427d850123264b040af855900d2109c0078dd88007000400193770b95009694e8001000a01fc1d082370bca00940ce8729020e106408640d5817e03d40008103020200ac43580d4825b01a4253861904fe1b7c466841500fd04ae00080692aae4c7c5f6806d043d02c625396a0805f00ac017405980020dca00ac72d05260052027c5050a9a33e46a3817d1a4100be000812b17c600bc02c8b94805f00045ec80fb016200bc5f08539009d02c6000802f01622a2c027812b134a19dc3968014809f00040e7804f00022f648848be0809f00045ec851d02562f8c39f85690afa03ec3c191cf1202429c312803d028e013c91d40a18d860282095c00101622a2c0178005039e04ac5f0929d07422e543848315022e) (ReplayFast.packedGroup 6 0x6341ae802b0002021c0eb8005031a1a843be827f0f7e241443f87e7119e4bc40ba808b179e04e2045c57104fe63640c184b7005d021e04581b501b2000401581551022242488c818d000a021a045c001002e06d406c802b02aa202431291bd0229021e90e81ae80df407c0ba405d8c4a46f403f403b805623a41b3818d02a200ea02bc4910d4602dc02e403b867e464c3ad81b4805b034c0544021807605aa00fc193019d0026073830d062a036a000c02b000204cc004810301fa492c0e54009805600840e7805701d600241378198801300b4937802d00ae008400f80010012408421186bf0c5a2cfa004c0010042375c0168057167e029c010802d0796073c2c0801f000204cc01586450c5a001c78d8271031201bcb0a854302023eac09281cb06ce0022037c02b00ae03ac01081cf003e0004099806f0342072a037c16502c2363a02bc02d0042007c2978581000207742b884b70362015c0e5806f2f02409c6eb815d02c2075407684d7040e0ed487e8d9f24f901be01684b70ae200840e7801f0a5e000409981990d3e125413f80b30d86022cc0b8e4f0c8a01bc46580c12a9e108436e405782a200b425b8056805b00b40008133004249540e7402d8042073c13f800102661a8401784a7005a06643f088cb0dba19b4043806901c5021e0158099013e169c075402d805e00840e780010266123405998170fc20c8a010c01f000204cc0078199005601b40758489013e02ccb3c887b110621cc3f5816900170ea40058f41005d002e2ec800a803f00ac00f810300020084054806d01d6003c0cc81bf0266040426580fb23963a0c3fd4021800204cc01586c9005a007c08180170042066404380eb0942027c047802f013714b4388408f8d421fe446980238fd21aba010c02b2a66102404780ea803f0004099801701ea158c0e5801f2b190006015800101fa072ca348102801305544048625001242841a540018002072c01080230136073c06b93ae813700ac13784950d4603acbc18571096e1f84465843d0305008e0108001039600ac04481cf0056154480f80ea804300040e5802b005e01d464d81ce800300ac0118189021a073c012811901d6122c000902703321254b314001804a00ac08c80eb00460624296809b091615c40ee8001021a073c092875b06de161405a815d0042066424a80c92f320482010c75b06de02d429680912f0202e405d84d709aa1ae40ef802105420fc208cc02b0046062408681cf004a14b4250826f0332024425880c8804700ac08b82dd000a005c0118025203e03ac635810081ff05bc01740f98a5204f491d40ed8a2a4a6c30140e984ee54ca03dd4b700f619049c987270512066c14b93b1039a00d206fc6410df5027623d83810846064404e40d98056037a069c02b025103360e080e0817b066c16940b5833e085cc0440a580560512044c00f00ea49840cc4085846e0e842f2919301124b72040c08503a501ae054806b000a070c0e98081010b44240e740798056055a035c2272266074a033c02b02c500fe0158146802714b41e598350d99003e03c802f007e004c007806d00d6571ca95811900ce1bac9374067801e004c036803f00f200bc29683cb096a1014a6485eb00cd01ae03c802f007e004c007806d00e201aa03cc3d7007e01ec009800f00da1994144811880d70a24097404980fe005c026806b04aa0602021c73f008500fe024803f051202d201fc03f001e004c35880ec809300fc009800f096a01b41e5852d2e0e588c2898041023100fe01f8049005e0d04c0491ea809300fc0248079096a4c6c015807f002e003c821806d009a1cfc03582550e260ef40214079801e034c33480d880d74ddc075404da6ee06b2024c54527c600bc25a800f00da1bd487f8048808703ec4f3403f8026003c06784b500da00fc9ed8041079617d201fd707005e004c007804d0199004e01f8043005e004c026c28900d6001a01fc013007e12d400780bd0e0e046a009c0130a8a12d4026847907a601e2026c04d00f300e4021800f096a01e410081fd0df9010e01f806d002617bc2a2800f096a0f2c296932727c610143758042807f01b400985ef0a8a00fc99393052e0d00fe25a806d007e003c270822b01fd00fe036803f096a0294115808501d1000600080f88217000408540978002025a019c001006500b6000802c83bb00040ee41e1800208820ecc0010505075e000827282e700040b94133800204ca09ac001026904de000813683a7000412641d1800256ba0d7c001035d06ae00081aa839f000427641cb800210d2084c0010211072600085648253000409441c78002172a0e2c00103f1070e000821e838300041a341bf80021f720dec001109106ee000890c836f000416c41b5800225e20d6c0010709069e0008fc0834b0004b154195800248da0c7c001135906360008ba4831300045d14185800226020bec00117e105ee0008be482ef00045a3417580022e5a0b1c00117d5057e0008bf282af00045fa414780022fea0a2c001151d04e60008b9882570004602411580022e6a088c00117f9040e0008c0a8203000460140eb80022fba070c0011529037e0008a7a81b70004607402980022ffa009c06d01b6466c8298029096a0a24017807b0025036e01484b5001e1bf2014c4b5263601b48cd802901b6))) (q (ReplayFast.packedGroup 6 0x5f2004c0c50012000a005c02b0391002607a802b00fa001494e801700fe069c08387350195001e062800b000e002401740078016001c00a8019097a10a422e8022803300044ec80a8802b001c000801b002e002c001801513b204340404015800e000400d8017001600ac00a802f00ea3bcc03540158016122422e80c3005606f400384291ca212f400a80cd133a038200ad7710015001e00d801700161174001802b002a001c00c8237253a00a433686a3090e09e430d86db119621e40de958880330054003801b002e002c22e8019015200b413c861b0166268a00cc015000e002c93080b3013e09dc00c401580360054014803b015100a62b9814900d5006e002800b000602cc04f8015015264340038277296e006624481e1005e0374914814a802b09bc005c00b003602a40018015203e00bc2048131002e183400c401b800a005c00a80770002002c06a40158016000c033801b000215cc00a929d026a06dc072401b8016019c35185810b121174001802b0036005c29780050ea61b0c0be813f02ee05e409a812506ba056c06889010a2a469c86d987725220a4438480bd0425006e884800b0ebe019200ac00b00ce1a8c22e80a0801701b422e80030056002c0be80150002498400d802f110601a411c848f0fd60a9400b990d000d0056015806d08ba002c0be8003002a00bc0b7888310fe1fac482858b002e643414c8006802b00ac036845d001605f40018015002e162c02e8900802b18fc00c400b80da000c015807523361d6c0869261097a151c0618135000262cc02d80990dce047a004c09f021d000e00180c5001202a4073800b008e0002005c0a9000a005c015802880130024062800b004a00149308001002a01fa011c0b30912027c70a95591ca10056884801680170314007806d0012005407a802b031a05f4019803f0ada027c05984130062001c144800b002e183c01792610002008c03e400b882600d443d888310e61fac005843e806b1194991869b005e12f406f40318b421f843f2887922aa118c27391aa804700ac036817d001e00fc209809f0ada00cc011866d088621c443a887922aa4c8c028870b005d008e0cd828900da00ac0978035025638eca338016802b031400a80030f7202a4015806d001e04e40bd836300460004930805902e6027c6e986651c21008e015801500061ee4054800f02720d8c00480f5027e4ef42c780611206001c8aa8051032e0f2200ac0030f7202a400480f5005600540d7806d02ea008c000877d082603a41608489000e005c32a9346804701b40ba83af0ef60d7410e40158d5a000c3dc80a90e920d8c3e0890510fe005400080c50037498407f401580061ee4054800901ea1df41b186ad0e921f04481915b11de001c482887f12021894015801b0c82005408884cb0a3e0d2c9ce83a90786189c1e2808d005e12e422f401b802e01fc18a8606802b1c2c07f40098006002406280050a5e02a4036800f032a15cc000801501b206ac09a80a506aa1d243134015805600540c681390d5a014a00ac02b06c243b4c00812a8013002400a80af00360bec0d7401b802e02bc08e918d302a202c8aa8022802b002400a8017000600ac06c80e1026e1a3400d909e8013005400b8003005615cc00480d901c21a340a48031065606aa004c0150ae6005c001802b0012039c1d7814902261dec08481a520220632004c015002e000c8c683611016456c8f68007001200ee34683af00aa00c43c48143041d002601580090215005600b80030056000400a80e70053519c014401581ae00ac00a800f018606f47144015802a02bc01d82fb031500ee00a80af0002005c3a1811d06c2463418998151016001c0e2889322b614ac8f0901724820bbc030805f0512066c30681a9017d005600b802b01b204dc0dd909e8007000c0bf8003036a0042001c0c50076000400186c9002a011c025916d120645548ad88ef000e0144b068645096e2cfc02c849680a3120c00b404b808e005480f802b02fa09bc091803e808f045c1d080050e12005c35e807e802b00bc01284a704fe00ac08b94270bee005c00a87ef21ee45b40958569008d00568b78015012d011e034802b025600fc07d87790be603e40be87f5075215c4256841d0fce4abc229403b818a00ec001805906aa0b1a01dc0c500061b24002801728ce0192011c02b274e044200dc7090061000e0158023031a000c0d781d7003603640ba837f008d000e001901f000600ac01d804a8047000c025802b004601dc01dc175024609bc09c4023805606bc0eb80d9003605d405781ee803700ac0d781d701b2015c09c80030096409c05384a90075000e025802f0006036405784a7003600ec0d7401b8036000c06c804b0056061403b808502ea0cfcc8e401b80060364015818d06ce00bc02581a10ece148400d8175002e04e40d784ad2c19000e025802b0006075c0c686a104fe01bc017802b010e005c02887f902ea234c04f8022810f00acb0684ad022a4ddc0ba406f84fe063401780f70271012e04380010056022c00b806f011e05d4250809b005e012c30c818d034a174204dc02b03ae05d404f809a811f000404580170056021c047802f009604b4350818c811f00ac80f81d680df000404580170056021c0eb813908122764037802e8117021c01581d7000a) (q (ReplayFast.packedGroup 5 0x2e0028017001215cc0db802f0a4e1b2400182370cda46fc19f83a100ee019400680fb026a002c272400d8e121264c8f40098056001c006801302f6031400a807900120004930802f26ee057a004c007001a000c062801500f2043401f835d0056004c0bd818f001204942c391950ff620f487b987725ea0a4400b852f0ea6643403d94b703c2031c3414015800e00ac006801302f6000c00a8147253a58dc0004015800e00ac006801302f615f41ae87830d420e74480803d02bd004e00680c5000e00ac036815702be004c00a8025007e438c48090a70c4a0d2c1d480fb251e053c00080990299005680f80c48027031480f8709000e0034015815f018a01b40ab8025007e1334520400d80060314004800f001a0014c8c80a9000200540098571055a23ca00ac0c5001e003400280a900060024c8c80010ea612b4479852f1479004e062800f001a001405480030012004c01784a704fe04943a996270a5e00542c3801902e2006c19f8997009e05b400e97bb08f500762a9842302a50066062859d002a02e400c80950cd21b146ea401b815200bc25381250ea6589c2c38171067e013c0b697bb08f602742a98423059a028c0c881b30a1a07846ec4019818a003c00680050152000c009802f094e1d4c29781250b0e0594090847501921452009c1250105003600180c5002615c42568019024e009400d852d204e5e0404886bb09aa39140064019818a004c00b800f0152407c256800f005e024c058401380060314004807f0ad2005c0078013003602a400e8019005d007600781250a5a12c486e97070282595c30683a90bde011402080ef02ca04ec150907f01560c04384873d2591006e092875b024e009429683cb21ba5c1c048854b0bc213540ce9380802700540048003003a03c406281250516004c00d875b004a0dbc27e852d079605c41fc854b0172018c0dc82ea8037003c054801b005e40a493782071bae2cfc038905e8037005c01586190091004e00a800900060074078805f018a01fc007929d002600bc07d801a80270084007852d079612c400980ef080a081c0ec80390275007600180c50012005403f81250b0e03cc7a58f2f10be3fd401b80730a5a0f2c082801d09ae07b40b68757004615cc0ac819b003d008e00b933f0001006e054802b002e0194b0d863d02f90056062801b005e005442f8069004d0056062801b004a003c0548015000200bc253827f0012068cb1b82a1015601a43848167205a02b200dc5550a9208c4b0a4015804a00bc06285570012000cc8c801700fe005434b80198c7a013200ac569005e1864015821b0e121cc426d81db0086) (ReplayFast.packedGroup 2 0x6280010012061c01581d100210006003802b000a005c000800300f20224884815e80070004007806a8003001400b800300021b2406a400380061d6c96082370d2619b41d0870900ee15cc36480050012001c01581b7005e002c79f8065001a02940bd83c71b7900360ce800d038d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37703 : (runProg 6 (evenMask 217) (s37703,get4 s37703 0) p37703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R Z4649 u106 106),Z1031,Z1031⟩,⟨Z1882,(R Z5776 u106 106),Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6979,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1219,Z5253,Z1219,Z1219⟩,⟨Z2049,(R Z5862 u106 106),Z2049,Z2049⟩,⟨(R u86 Z2769 86),(R Z7239 u30 30),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u14 Z478 14),Z3882,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1411 u92 92),Z5380,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2229 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2928 113),Z7428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4474,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5643,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7661,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1125 86),(R Z4682 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u109 Z1925 109),Z5792,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,(R (R Z7052 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u86 Z283 86),Z3741,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1302 u93 93),Z5282,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u8 Z2065 8),(R Z5994 u30 30),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u23 Z2796 23),(R (R Z7277 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u107 Z554 107),Z4220,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1430 12),Z5408,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2247 43),Z6470,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2970,(R (R Z7473 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z923,Z4508,Z923,Z923⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5669,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3191,Z7707,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1145 86),Z4712,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1966,Z5815,Z1966,Z1966⟩,⟨Z2672,Z7125,Z2672,Z2672⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3810,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1339,Z5304,Z1339,Z1339⟩,⟨(R Z2097 u72 72),(R (R Z6097 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2836 u87 87),(R (R Z7344 u16 16) u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4274,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1573 29),Z5596,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3007 43),Z7517,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z988 u87 87),Z4573,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1782 u106 106),Z5698,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2518 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3236 u64 64),(R Z7772 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3652,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u23 Z1162 23),Z5206,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2017,(R Z5840 u106 106),Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R Z7186 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3859,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1362,Z5350,Z1362,Z1362⟩,⟨Z2179,Z6206,Z2179,Z2179⟩,⟨(R Z2866 u64 64),(R Z7389 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z755,Z4444,Z755,Z755⟩,⟨(R u23 Z1589 23),Z5624,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2332 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3054,(R Z7600 u30 30),Z3054,Z3054⟩⟩,⟨⟨Z1004,(R Z4599 u106 106),Z1004,Z1004⟩,⟨Z1850,Z5759,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6889,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,(R (R Z7817 u64 64) u128 128),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z4656,Z1038,Z1038⟩,⟨Z1886,Z5780,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z7001 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1240 86),Z5257,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u8 Z2053 8),Z5866,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u86 Z2773 86),(R (R Z7248 u30 30) u92 92),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3886,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1417,Z5389,Z1417,Z1417⟩,⟨(R u107 Z2234 107),(R Z6310 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,Z7436,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4488,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1653,Z5647,Z1653,Z1653⟩,⟨Z2435,Z6758,Z2435,Z2435⟩,⟨(R u109 Z3137 109),Z7673,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1132 86),(R Z4686 u106 106),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1943,Z5800,Z1943,Z1943⟩,⟨Z2659,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z302 8),Z3760,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1309,Z5289,Z1309,Z1309⟩,⟨(R u8 Z2069 8),(R (R Z6026 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2804,(R (R Z7289 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z559 u76 76),(R Z4230 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1435,Z5412,Z1435,Z1435⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6518,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2979,(R (R Z7487 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z936,Z4558,Z936,Z936⟩,⟨Z1731,Z5676,Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z6801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3203,(R (R Z7738 u30 30) u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u23 Z1150 23),Z4728,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1976,(R Z5824 u106 106),Z1976,Z1976⟩,⟨Z2676,(R Z7139 u30 30),Z2676,Z2676⟩⟩,⟨⟨(R u8 Z356 8),Z3823,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1343,Z5308,Z1343,Z1343⟩,⟨(R Z2101 u72 72),(R Z6130 u92 92),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2840,(R (R Z7362 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4290 u106 106),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 Z1577 23),Z5610,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2317 109),Z6607,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3018 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z992,Z4577,Z992,Z992⟩,⟨(R u43 Z1804 43),Z5702,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2522,(R Z6849 u30 30),Z2522,Z2522⟩,⟨(R Z3258 u128 128),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3658,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u23 Z1166 23),Z5238,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2022,Z5847,Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z7193 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3863,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1382,Z5358,Z1382,Z1382⟩,⟨(R u43 Z2213 43),Z6222,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z772,(R Z4448 u106 106),Z772,Z772⟩,⟨Z1604,Z5630,Z1604,Z1604⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6719,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3075 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1008,Z4612,Z1008,Z1008⟩,⟨Z1859,Z5763,Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z6901 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,(R (R Z7831 u64 64) u128 128),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z4673 u106 106),Z1042,Z1042⟩,⟨Z1890,Z5784,Z1890,Z1890⟩,⟨Z2634,(R (R Z7015 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z5271 u106 106),Z1254,Z1254⟩,⟨Z2057,Z5870,Z2057,Z2057⟩,⟨Z2777,(R Z7255 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4189,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u12 Z1421 12),Z5395,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2239 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2957,(R Z7445 u92 92),Z2957,Z2957⟩⟩,⟨⟨Z883,(R Z4492 u106 106),Z883,Z883⟩,⟨(R Z1672 u92 92),Z5651,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6771 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3153 u93 93),(R (R Z7686 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1136 86),(R Z4690 u106 106),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1950,(R Z5805 u106 106),Z1950,Z1950⟩,⟨Z2664,(R (R Z7094 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z309 8),Z3764,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1316,Z5295,Z1316,Z1316⟩,⟨Z2080,Z6058,Z2080,Z2080⟩,⟨Z2816,(R (R Z7311 u16 16) u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u12 Z581 12),Z4240,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5416,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u107 Z2276 107),(R Z6554 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,(R (R Z7500 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z960,(R Z4565 u106 106),Z960,Z960⟩,⟨Z1756,(R Z5687 u106 106),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1154 23),Z5198,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1990,Z5828,Z1990,Z1990⟩,⟨Z2680,(R (R Z7162 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z363 8),Z3830,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1354 u92 92),Z5312,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6166 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z724,Z4304,Z724,Z724⟩,⟨(R u23 Z1581 23),Z5614,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3033 107),Z7554,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z996,Z4582,Z996,Z996⟩,⟨(R u107 Z1827 107),Z5706,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z183,Z3671,Z183,Z183⟩,⟨(R u23 Z1173 23),Z5242,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2035,(R Z5854 u106 106),Z2035,Z2035⟩,⟨Z2745,Z7204,Z2745,Z2745⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1397,Z5362,Z1397,Z1397⟩,⟨(R u43 Z2218 43),(R Z6241 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,Z7405,Z2879,Z2879⟩⟩,⟨⟨Z776,Z4455,Z776,Z776⟩,⟨(R (R Z1619 u87 87) u93 93),Z5634,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2357 109),Z6734,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7643 u30 30) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1016,(R Z4626 u106 106),Z1016,Z1016⟩,⟨Z1869,Z5767,Z1869,Z1869⟩,⟨Z2574,(R Z6920 u16 16),Z2574,Z2574⟩,⟨Z3433,(R (R Z7848 u64 64) u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4677 u106 106),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z1910 45),Z5788,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2645,(R Z7043 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z1283,Z5275,Z1283,Z1283⟩,⟨Z2061,Z5958,Z2061,Z2061⟩,⟨Z2781,(R Z7263 u30 30),Z2781,Z2781⟩⟩,⟨⟨(R u43 Z525 43),Z4206,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1426,(R Z5404 u106 106),Z1426,Z1426⟩,⟨(R u43 Z2243 43),Z6370,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2962,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z908 u22 22),Z4499,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5665,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2483,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2483,Z2483⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7695 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1141 86),Z4700,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1959,Z5811,Z1959,Z1959⟩,⟨Z2668,(R Z7109 u30 30),Z2668,Z2668⟩⟩,⟨⟨Z341,Z3793,Z341,Z341⟩,⟨Z1323,(R Z5299 u106 106),Z1323,Z1323⟩,⟨Z2087,Z6078,Z2087,Z2087⟩,⟨Z2827,(R (R Z7333 u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u12 Z589 12),Z4252,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u86 Z1560 86),(R Z5592 u106 106),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u45 Z2300 45),(R Z6578 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2997 u106 106),Z7508,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z983 u87 87),Z4569,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1778 u106 106),(R Z5694 u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2514 113),Z6821,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1158 23),(R Z5202 u106 106),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1994,Z5835,Z1994,Z1994⟩,⟨(R u49 Z2688 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3847,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1358,(R Z5346 u106 106),Z1358,Z1358⟩,⟨Z2175,Z6190,Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R Z7383 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4424,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1585 29),(R Z5619 u106 106),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2328 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3042 107),Z7583,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1000,Z4592,Z1000,Z1000⟩,⟨Z1840,(R Z5755 u106 106),Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3680,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1208 23),Z5246,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2044,(R Z5858 u106 106),Z2044,Z2044⟩,⟨(R Z2759 u22 22),(R Z7228 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3878,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1407 u92 92),(R Z5376 u106 106),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6270 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u128 128),(R Z7414 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4462,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1625,(R Z5639 u106 106),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6738 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7651 u64 64) u92 92) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1022,Z4636,Z1022,Z1022⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,(R Z4650 u106 106),Z1034,Z1034⟩,⟨Z1883,(R Z5777 u106 106),Z1883,Z1883⟩,⟨(R u113 Z2613 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u8 Z1220 8),Z5254,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2050,Z5863,Z2050,Z2050⟩,⟨(R u86 Z2770 86),Z7240,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3883,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1412,Z5381,Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),Z7429,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5644,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6754 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7664,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1126 86),(R Z4683 u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u109 Z1930 109),Z5795,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,(R Z7056 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u86 Z292 86),Z3756,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1305 u93 93),Z5283,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2066,Z6010,Z2066,Z2066⟩,⟨(R u23 Z2797 23),Z7281,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1431,Z5409,Z1431,Z1431⟩,⟨(R u43 Z2248 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2971,(R (R Z7478 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u86 Z926 86),Z4512,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5670,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z6794,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3193,(R (R Z7711 u64 64) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1146 86),Z4716,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1967,(R Z5817 u106 106),Z1967,Z1967⟩,⟨Z2673,(R (R Z7128 u30 30) u92 92),Z2673,Z2673⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3811,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1340,Z5305,Z1340,Z1340⟩,⟨(R Z2098 u72 72),Z6102,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2837 u87 87),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4276,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5597,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3009 43),(R Z7523 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z989,Z4574,Z989,Z989⟩,⟨Z1784,Z5699,Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3237,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3653,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u23 Z1163 23),Z5207,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2018,(R Z5841 u106 106),Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3860,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1365,Z5351,Z1365,Z1365⟩,⟨(R u43 Z2210 43),Z6210,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2867,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z756,(R Z4445 u106 106),Z756,Z756⟩,⟨(R u23 Z1590 23),(R Z5626 u106 106),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6706 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3061,(R Z7601 u30 30),Z3061,Z3061⟩⟩,⟨⟨Z1005,(R Z4600 u106 106),Z1005,Z1005⟩,⟨Z1853,Z5760,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6892 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,Z7818,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u92 92),Z4664,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1887,Z5781,Z1887,Z1887⟩,⟨Z2626,(R Z7003 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z3712,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1242 86),Z5268,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2054,Z5867,Z2054,Z2054⟩,⟨Z2774,(R Z7250 u92 92),Z2774,Z2774⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3906,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1418,(R Z5391 u106 106),Z1418,Z1418⟩,⟨(R u107 Z2235 107),Z6330,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,Z7442,Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4489 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,Z5648,Z1654,Z1654⟩,⟨(R Z2456 u64 64),Z6761,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3139 109),Z7675,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1133 86),(R Z4687 u106 106),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1944,(R Z5802 u106 106),Z1944,Z1944⟩,⟨Z2661,(R (R Z7081 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z304 8),Z3761,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1310,Z5290,Z1310,Z1310⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨(R u23 Z2806 23),(R (R Z7291 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4231 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),Z5413,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6530 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2983,(R (R Z7488 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u23 Z941 23),Z4560,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1742,Z5678,Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3204,(R (R Z7739 u30 30) u92 92),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1151 23),Z4732,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1982,(R Z5825 u106 106),Z1982,Z1982⟩,⟨Z2677,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z357 8),Z3826,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1351,Z5309,Z1351,Z1351⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6134 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R (R Z7363 u16 16) u30 30),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4291 u106 106),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1578,(R Z5611 u106 106),Z1578,Z1578⟩,⟨(R u109 Z2320 109),Z6618,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3019 43),(R Z7531 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z993,Z4578,Z993,Z993⟩,⟨(R u107 Z1815 107),Z5703,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z6850 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3260 u128 128),(R Z7782 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3660,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u23 Z1167 23),Z5239,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2025,Z5848,Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z7196,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,Z5359,Z1383,Z1383⟩,⟨(R u43 Z2214 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,Z7399,Z2873,Z2873⟩⟩,⟨⟨Z773,Z4450,Z773,Z773⟩,⟨Z1605,Z5631,Z1605,Z1605⟩,⟨(R u45 Z2337 45),Z6725,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3076,Z7620,Z3076,Z3076⟩⟩,⟨⟨Z1009,Z4616,Z1009,Z1009⟩,⟨Z1862,Z5764,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6906,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,Z7834,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z4674 u106 106),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u45 Z1892 45),Z5785,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2637,(R (R Z7021 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u29 Z1255 29),Z5272,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2058 8),Z5872,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u86 Z2778 86),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4191,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1422,Z5396,Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R (R Z6347 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,(R Z7447 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R Z904 u22 22),Z4496,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5652,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2476,(R Z6773 u16 16),Z2476,Z2476⟩,⟨Z3158,(R (R Z7687 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1138 86),(R Z4691 u106 106),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1953,(R Z5806 u106 106),Z1953,Z1953⟩,⟨Z2665,Z7095,Z2665,Z2665⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3765,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1317,Z5296,Z1317,Z1317⟩,⟨Z2081,(R Z6065 u30 30),Z2081,Z2081⟩,⟨Z2818,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4244,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5417,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u45 Z2297 45),(R Z6558 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2993 u106 106),(R Z7502 u92 92),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z970,(R Z4566 u106 106),Z970,Z970⟩,⟨Z1769,Z5689,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1155 23),Z5199,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1991,Z5829,Z1991,Z1991⟩,⟨Z2681,(R (R Z7171 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z365 8),Z3831,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1355 u92 92),Z5340,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z7377 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4306,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1582,Z5615,Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z6638,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3035 107),(R (R Z7556 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z997,Z4584,Z997,Z997⟩,⟨(R u107 Z1828 107),Z5707,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3672,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1201,Z5243,Z1201,Z1201⟩,⟨Z2038,(R Z5855 u106 106),Z2038,Z2038⟩,⟨Z2748,Z7216,Z2748,Z2748⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1398,Z5373,Z1398,Z1398⟩,⟨(R u43 Z2222 43),(R Z6250 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,Z7406,Z2885,Z2885⟩⟩,⟨⟨Z813,Z4458,Z813,Z813⟩,⟨(R (R Z1620 u87 87) u93 93),Z5635,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2358 109),Z6735,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7644 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1018,(R Z4627 u106 106),Z1018,Z1018⟩,⟨Z1870,(R Z5768 u106 106),Z1870,Z1870⟩,⟨Z2575,(R Z6926 u16 16),Z2575,Z2575⟩,⟨Z3434,(R (R Z7852 u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1122 86),(R Z4679 u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1913,Z5789,Z1913,Z1913⟩,⟨Z2646,Z7045,Z2646,Z2646⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3735,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1284,Z5276,Z1284,Z1284⟩,⟨(R u8 Z2062 8),Z5962,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z530 43),Z4208,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u12 Z1427 12),(R Z5405 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u43 Z2244 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2963,(R Z7459 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u86 Z920 86),Z4500,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1678,(R Z5666 u106 106),Z1678,Z1678⟩,⟨(R Z2484 u128 128),Z6779,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1142 86),Z4702,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1962,Z5812,Z1962,Z1962⟩,⟨Z2669,Z7112,Z2669,Z2669⟩⟩,⟨⟨Z344,Z3794,Z344,Z344⟩,⟨Z1327,(R Z5300 u106 106),Z1327,Z1327⟩,⟨Z2089,Z6085,Z2089,Z2089⟩,⟨Z2830,(R Z7337 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4262,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u86 Z1563 86),Z5593,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2306 45),(R Z6590 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2998 u106 106),Z7509,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z984 u87 87),Z4570,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1779 u106 106),(R Z5695 u106 106),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2515 113),Z6823,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z7768 u64 64) u92 92) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1159 23),Z5203,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1995,Z5836,Z1995,Z1995⟩,⟨(R u49 Z2700 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3849,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1359 u92 92),Z5347,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2176,(R Z6194 u92 92),Z2176,Z2176⟩,⟨Z2863,(R Z7384 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z751,Z4430,Z751,Z751⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5621,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨Z2329,Z6678,Z2329,Z2329⟩,⟨(R u107 Z3044 107),(R (R Z7588 u30 30) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1001,Z4596,Z1001,Z1001⟩,⟨Z1841,Z5756,Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,Z7805,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3682,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5248,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2046,(R Z5859 u106 106),Z2046,Z2046⟩,⟨Z2762,(R Z7229 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3879,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z1408 u92 92),Z5377,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2226 107),(R Z6278 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u128 128),(R (R Z7422 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4464,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1630,(R Z5640 u106 106),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6739 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R Z7654 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z1025,Z4640,Z1025,Z1025⟩,⟨Z1877,Z5773,Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u92 92),(R Z4651 u106 106),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1884,(R Z5778 u106 106),Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3707,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1221 8),Z5255,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2051,Z5864,Z2051,Z2051⟩,⟨Z2771,Z7246,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3884,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1414,(R Z5384 u106 106),Z1414,Z1414⟩,⟨(R u107 Z2232 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4480,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5645,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6755 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7666 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1127 86),(R Z4684 u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u109 Z1931 109),(R Z5796 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2653,(R (R Z7059 u16 16) u30 30),Z2653,Z2653⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3758,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1306 u93 93),(R Z5286 u106 106),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u8 Z2067 8),Z6018,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2801,(R (R Z7282 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z557 107),Z4228,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u12 Z1432 12),Z5410,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6492 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2973,(R (R Z7482 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u86 Z927 86),Z4554,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5671,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2503 49),(R Z6796 u92 92),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3201,(R (R Z7732 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1147 86),Z4720,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1969,Z5819,Z1969,Z1969⟩,⟨Z2674,(R Z7134 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3813,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1341,Z5306,Z1341,Z1341⟩,⟨(R Z2099 u72 72),Z6110,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2838 u87 87),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4280,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1575 29),Z5608,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2315 109),Z6605,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3011 43),(R Z7525 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z990,Z4575,Z990,Z990⟩,⟨(R u43 Z1789 43),Z5700,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R Z6843 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3248,(R Z7776 u30 30),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3654,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u23 Z1164 23),Z5235,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2020,(R Z5842 u106 106),Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z7191,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z5353,Z1371,Z1371⟩,⟨(R u43 Z2211 43),Z6214,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2869,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z758,(R Z4446 u106 106),Z758,Z758⟩,⟨Z1591,Z5627,Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z6713,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,(R Z7602 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z1006,Z4604,Z1006,Z1006⟩,⟨Z1856,Z5761,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6895,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,(R (R Z7822 u64 64) u128 128),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u92 92),Z4668,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1888,Z5782,Z1888,Z1888⟩,⟨Z2628,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z3713,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1245,Z5269,Z1245,Z1245⟩,⟨Z2055,Z5868,Z2055,Z2055⟩,⟨(R u86 Z2775 86),(R Z7251 u92 92),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z3950 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1419 12),Z5392,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2236 107),Z6338,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2949,(R (R Z7443 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4490 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,Z5649,Z1659,Z1659⟩,⟨(R Z2457 u16 16),(R (R Z6763 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3143 109),(R (R Z7677 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1134 86),(R Z4688 u106 106),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1947,(R Z5803 u106 106),Z1947,Z1947⟩,⟨Z2662,Z7083,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z307 8),Z3762,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1311,(R Z5292 u106 106),Z1311,Z1311⟩,⟨Z2077,(R Z6037 u16 16),Z2077,Z2077⟩,⟨(R u23 Z2807 23),(R (R Z7292 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4232 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5414,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u107 Z2273 107),(R (R Z6534 u30 30) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2985,Z7489,Z2985,Z2985⟩⟩,⟨⟨(R u23 Z953 23),Z4562,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1754,(R Z5681 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z6806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1152 23),Z5195,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1985,(R Z5826 u106 106),Z1985,Z1985⟩,⟨Z2678,(R (R Z7151 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z359 8),Z3828,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1352,Z5310,Z1352,Z1352⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6138,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2844,(R (R Z7364 u16 16) u30 30),Z2844,Z2844⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R Z4292 u106 106),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1579,Z5612,Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z994,Z4579,Z994,Z994⟩,⟨(R u107 Z1818 107),Z5704,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z6851 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3261 u128 128),(R Z7783 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3666,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1168 23),Z5240,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2028,Z5850,Z2028,Z2028⟩,⟨Z2734,Z7200,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5360,Z1384,Z1384⟩,⟨(R u43 Z2216 43),(R Z6237 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2876,Z7400,Z2876,Z2876⟩⟩,⟨⟨Z774,Z4452,Z774,Z774⟩,⟨Z1608,(R Z5632 u106 106),Z1608,Z1608⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6730 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1012,Z4620,Z1012,Z1012⟩,⟨Z1863,Z5765,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6911,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3403,(R (R Z7836 u64 64) u128 128),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z4675 u106 106),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u45 Z1904 45),Z5786,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2639,(R (R Z7026 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1267 29),Z5273,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2059 8),Z5953,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u86 Z2779 86),(R Z7259 u30 30),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4202,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u12 Z1423 12),Z5401,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2241 107),(R Z6362 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2959,(R Z7448 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z905 u22 22),Z4497,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5663,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2479,(R Z6776 u16 16),Z2479,Z2479⟩,⟨Z3163,(R (R Z7688 u30 30) u92 92),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1139 86),(R Z4692 u106 106),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1955,Z5807,Z1955,Z1955⟩,⟨Z2666,(R Z7098 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u23 Z316 23),Z3773,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1321,Z5297,Z1321,Z1321⟩,⟨Z2083,Z6073,Z2083,Z2083⟩,⟨Z2819,(R (R Z7323 u16 16) u30 30),Z2819,Z2819⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4246,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u86 Z1556 86),Z5588,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2298 45),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2995 u106 106),Z7506,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z971,(R Z4567 u106 106),Z971,Z971⟩,⟨Z1770,Z5691,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6819 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1156 23),Z5200,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1992,Z5830,Z1992,Z1992⟩,⟨(R u49 Z2682 49),(R Z7173 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3842,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1356 u92 92),Z5342,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6174,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R Z7380 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4308,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5616,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2326 109),Z6646,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3037 107),(R Z7569 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z998,Z4586,Z998,Z998⟩,⟨Z1833,Z5753,Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3674,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1206 23),Z5244,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2041,(R Z5856 u106 106),Z2041,Z2041⟩,⟨(R Z2756 u22 22),(R (R Z7226 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3875,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1399,Z5374,Z1399,Z1399⟩,⟨(R u43 Z2223 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2887 u128 128),(R (R Z7410 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z4460,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5636,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2363 109),Z6736,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u92 92),(R Z7646 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1019,(R Z4628 u106 106),Z1019,Z1019⟩,⟨Z1873,Z5770,Z1873,Z1873⟩,⟨(R u49 Z2576 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1123 86),(R Z4680 u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u109 Z1918 109),(R Z5790 u106 106),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,Z7047,Z2647,Z2647⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3737,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1296,(R Z5279 u106 106),Z1296,Z1296⟩,⟨Z2063,Z5982,Z2063,Z2063⟩,⟨(R u23 Z2791 23),(R (R Z7271 u64 64) u128 128),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u43 Z531 43),Z4214,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1428,(R Z5406 u106 106),Z1428,Z1428⟩,⟨(R u43 Z2245 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2965,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z921 86),Z4504,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5667,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2485 u128 128),Z6781,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3183 u30 30),(R Z7701 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1143 86),Z4704,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1964,Z5813,Z1964,Z1964⟩,⟨Z2670,Z7115,Z2670,Z2670⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3795,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1330 u30 30),(R Z5301 u106 106),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2092,Z6089,Z2092,Z2092⟩,⟨Z2834,(R Z7341 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4266,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5594,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2309 45),(R Z6594 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R (R Z7511 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z985 u87 87),Z4571,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1780,(R Z5696 u106 106),Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z6824,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3234 u64 64),(R Z7770 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,⟨(R u23 Z1160 23),Z5204,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1996,(R Z5838 u106 106),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R Z7183 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3854,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1360,Z5348,Z1360,Z1360⟩,⟨Z2177,(R Z6198 u30 30),Z2177,Z2177⟩,⟨(R Z2864 u64 64),(R Z7386 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z752,Z4432,Z752,Z752⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5622,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2330 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3045 107),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1002,(R Z4597 u106 106),Z1002,Z1002⟩,⟨Z1847,Z5757,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,(R (R Z7811 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3683,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 Z1210 23),Z5250,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2047,(R Z5860 u106 106),Z2047,Z2047⟩,⟨(R u86 Z2764 86),(R (R Z7237 u64 64) u128 128),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u12 Z475 12),Z3880,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1409 u92 92),Z5378,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2227 107),(R Z6282 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u128 128),(R Z7424 u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4466,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5641 u106 106),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6740,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7657 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1027,Z4644,Z1027,Z1027⟩,⟨Z1879,(R Z5774 u106 106),Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R Z6973 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u92 92),(R Z4652 u106 106),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1885,Z5779,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1238 86),Z5256,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2052,Z5865,Z2052,Z2052⟩,⟨Z2772,(R (R Z7247 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3885,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1416 12),Z5388,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u107 Z2233 107),(R Z6309 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R Z7434 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4484,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5646,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6757,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z7672 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1130 86),(R Z4685 u106 106),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1939,Z5798,Z1939,Z1939⟩,⟨Z2654,(R Z7062 u16 16),Z2654,Z2654⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1307,Z5288,Z1307,Z1307⟩,⟨(R u8 Z2068 8),(R (R Z6025 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u23 Z2802 23),(R (R Z7286 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4229 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u12 Z1433 12),Z5411,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u43 Z2250 43),Z6506,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2976,(R (R Z7485 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z933,Z4556,Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5674 u106 106),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z6800,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,(R (R Z7733 u30 30) u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1149 23),Z4724,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1973,(R Z5823 u106 106),Z1973,Z1973⟩,⟨Z2675,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z354 8),Z3817,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1342,Z5307,Z1342,Z1342⟩,⟨(R Z2100 u72 72),Z6114,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2839 u87 87),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4284,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1576 29),Z5609,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2316 109),Z6606,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),(R Z7526 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z991,Z4576,Z991,Z991⟩,⟨(R u43 Z1801 43),Z5701,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3252,(R Z7777 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3656,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u23 Z1165 23),Z5237,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2021,Z5845,Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z7192 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z5357 u106 106),Z1381,Z1381⟩,⟨(R u43 Z2212 43),Z6218,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z767,(R Z4447 u106 106),Z767,Z767⟩,⟨(R u23 Z1592 23),Z5629,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2335 45),(R Z6715 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1007,Z4608,Z1007,Z1007⟩,⟨Z1858,(R Z5762 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R (R Z7826 u64 64) u128 128),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u92 92),Z4672,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1889,Z5783,Z1889,Z1889⟩,⟨Z2633,Z7010,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5270,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2056 8),Z5869,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u86 Z2776 86),(R Z7252 u92 92),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z512,Z3962,Z512,Z512⟩,⟨Z1420,Z5393,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R (R Z6345 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2952,(R (R Z7444 u30 30) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4491 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1665,Z5650,Z1665,Z1665⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6767 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3145 109),(R (R Z7681 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1135 86),(R Z4689 u106 106),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1949,(R Z5804 u106 106),Z1949,Z1949⟩,⟨Z2663,Z7092,Z2663,Z2663⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3763,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1315,Z5294,Z1315,Z1315⟩,⟨Z2078,(R Z6038 u16 16),Z2078,Z2078⟩,⟨Z2815,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z579 12),Z4236,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5415,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u107 Z2274 107),(R Z6550 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2987,(R Z7492 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R u23 Z954 23),Z4564,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1755,Z5683,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6810,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u128 128),(R Z7742 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1153 23),Z5196,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1988,(R Z5827 u106 106),Z1988,Z1988⟩,⟨Z2679,Z7160,Z2679,Z2679⟩⟩,⟨⟨(R u8 Z360 8),Z3829,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1353,Z5311,Z1353,Z1353⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6158,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4296,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u23 Z1580 23),Z5613,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2323 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3031 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z995,Z4580,Z995,Z995⟩,⟨(R u107 Z1819 107),Z5705,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3262 u128 128),(R Z7784 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z177,Z3670,Z177,Z177⟩,⟨(R u23 Z1172 23),(R Z5241 u106 106),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2032,(R Z5853 u106 106),Z2032,Z2032⟩,⟨Z2736,(R (R Z7201 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1385,Z5361,Z1385,Z1385⟩,⟨(R u43 Z2217 43),(R Z6238 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R Z7401 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z775,Z4454,Z775,Z775⟩,⟨Z1617,Z5633,Z1617,Z1617⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6732 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1014,(R Z4625 u106 106),Z1014,Z1014⟩,⟨Z1866,Z5766,Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R (R Z7841 u64 64) u128 128),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1078 86),(R Z4676 u106 106),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R u45 Z1905 45),Z5787,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2640,(R (R Z7035 u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨Z244,Z3724,Z244,Z244⟩,⟨Z1278,Z5274,Z1278,Z1278⟩,⟨Z2060,Z5954,Z2060,Z2060⟩,⟨(R u86 Z2780 86),(R Z7262 u30 30),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4204,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u12 Z1425 12),(R Z5403 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2242,(R Z6366 u30 30),Z2242,Z2242⟩,⟨Z2960,(R Z7451 u92 92),Z2960,Z2960⟩⟩,⟨⟨(R Z906 u22 22),Z4498,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5664,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R Z2482 u128 128),(R Z6777 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7689 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1140 86),Z4696,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨Z2667,(R (R Z7106 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u23 Z320 23),Z3774,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1322,(R Z5298 u106 106),Z1322,Z1322⟩,⟨Z2086,Z6077,Z2086,Z2086⟩,⟨Z2821,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4248,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1558,Z5590,Z1558,Z1558⟩,⟨(R u45 Z2299 45),(R Z6574 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u106 106),Z7507,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z972,(R Z4568 u106 106),Z972,Z972⟩,⟨Z1776,(R Z5693 u106 106),Z1776,Z1776⟩,⟨(R u113 Z2513 113),(R Z6820 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3210 u128 128),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1157 23),Z5201,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1993,Z5832,Z1993,Z1993⟩,⟨(R u49 Z2687 49),(R Z7177 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3843,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1357 u92 92),Z5344,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6186,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4422,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1584 29),Z5617,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2327 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3041 107),(R (R Z7577 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z999,Z4588,Z999,Z999⟩,⟨Z1837,Z5754,Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3675,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5245,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2043,(R Z5857 u106 106),Z2043,Z2043⟩,⟨(R Z2757 u22 22),Z7227,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3876,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1400,Z5375,Z1400,Z1400⟩,⟨(R u43 Z2224 43),(R Z6266 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),Z7412,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4461,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5638 u106 106),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6737,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7647 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1021,Z4632,Z1021,Z1021⟩,⟨Z1875,Z5771,Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1124 86),(R Z4681 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u109 Z1924 109),Z5791,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,Z7051,Z2648,Z2648⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3739,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R Z1301 u93 93),Z5281,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u8 Z2064 8),(R Z5990 u92 92),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2795,Z7272,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),Z4216,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u12 Z1429 12),(R Z5407 u106 106),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6462,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2968,(R (R Z7467 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u86 Z922 86),Z4506,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5668,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2486 u128 128),Z6788,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1144 86),Z4708,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1965,Z5814,Z1965,Z1965⟩,⟨Z2671,(R (R Z7117 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z348 u72 72),Z3800,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1338,(R Z5302 u106 106),Z1338,Z1338⟩,⟨Z2096,Z6094,Z2096,Z2096⟩,⟨(R Z2835 u87 87),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4268,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5595,Z1572,Z1572⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u43 Z3005 43),(R Z7513 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z986,Z4572,Z986,Z986⟩,⟨(R Z1781 u106 106),(R Z5697 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2517 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3235 u64 64),(R Z7771 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨(R u23 Z1161 23),Z5205,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2008,(R Z5839 u106 106),Z2008,Z2008⟩,⟨(R u113 Z2712 113),(R Z7185 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3858,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1361,Z5349,Z1361,Z1361⟩,⟨Z2178,Z6202,Z2178,Z2178⟩,⟨(R Z2865 u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z753,Z4440,Z753,Z753⟩,⟨(R u29 Z1588 29),Z5623,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2331 45),Z6694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,(R Z7599 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z1003,(R Z4598 u106 106),Z1003,Z1003⟩,⟨Z1849,Z5758,Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R Z6885 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R (R Z7816 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z194,Z3684,Z194,Z194⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5252 u106 106),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2048,(R Z5861 u106 106),Z2048,Z2048⟩,⟨Z2768,(R Z7238 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z477 14),Z3881,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1410 u92 92),Z5379,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6286 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z7426,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z4468,(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5642 u106 106),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6742,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3113 45),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1028,Z4648,Z1028,Z1028⟩,⟨Z1880,(R Z5775 u106 106),Z1880,Z1880⟩,⟨(R u113 Z2605 113),Z6976,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37703 ok37703)
