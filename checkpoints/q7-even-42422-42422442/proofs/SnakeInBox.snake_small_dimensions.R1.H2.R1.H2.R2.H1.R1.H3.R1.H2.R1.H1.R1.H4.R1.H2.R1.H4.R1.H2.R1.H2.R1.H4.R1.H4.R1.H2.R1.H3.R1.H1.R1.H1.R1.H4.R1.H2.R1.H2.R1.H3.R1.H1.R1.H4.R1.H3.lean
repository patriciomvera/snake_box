import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s16269 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 134154579509308) (lf 90119) (lf 90119)) (lf 64324987412501) (lf 1663131) (lf 107214866743354)) (node (node (lf 5301723143) (lf 129749620490252) (lf 5301723143) (lf 5301723143)) (lf 35738221977645) (lf 860263) (lf 819747494782369820)) (node (node (lf 12550660251) (lf 101166478917674) (lf 12550660251) (lf 12550660251)) (lf 8486430125394151096454) (lf 1103514964915290292) (lf 819742000042917918)) (node (lf 15637881001) (lf 6510223437) (lf 3309933) (lf 918834384642506806))) (node (node (node (lf 1335435) (lf 97861903990792) (lf 1335435) (lf 1335435)) (lf 1098979476296319140) (lf 1892581) (lf 109964249792584)) (node (node (lf 46732801187861) (lf 6272631656766815633428) (lf 46732801187861) (lf 46732801187861)) (lf 4228341791) (lf 15906726091) (lf 918833285130780700)) (node (node (lf 1302681) (lf 855785096216035378) (lf 1302681) (lf 1302681)) (lf 1663051) (lf 2007277) (lf 6863008542915004121128)) (node (lf 59927477723179) (lf 9003002018649834406036) (lf 107212585041944) (lf 927851479636181056))) (node (node (node (lf 13221666949) (lf 129749619949580) (lf 13221666949) (lf 13221666949)) (lf 105015642841255) (lf 7047258181) (lf 774702703086764056)) (node (node (lf 954862087250813060) (lf 765702100633337892) (lf 954862087250813060) (lf 954862087250813060)) (lf 1613893) (lf 1067481769849749676) (lf 116553870213148)) (node (node (lf 99517413531813) (lf 1062957271447273532) (lf 99517413531813) (lf 99517413531813)) (lf 3984911095072614334532) (lf 3178765) (lf 6863008545114027376684)) (node (lf 4228210703) (lf 1728711) (lf 13087014940) (lf 116009885581324))) (node (node (node (lf 2885787659) (lf 93463857414156) (lf 2885787659) (lf 2885787659)) (lf 34638710399019) (lf 15369543845) (lf 927825091357048856)) (node (node (lf 12282224791) (lf 1062939679261163556) (lf 12282224791) (lf 12282224791)) (lf 8412670172896167502018) (lf 1990771) (lf 6862963501421172195358)) (node (lf 819747502366670982) (lf 4058707078566841499662) (lf 3162419) (lf 837768491032854580)) (node (lf 133602945179827) (lf 14564368585) (lf 98966985769012) (lf 950357389318963242)))) (node (node (node (node (lf 548875) (lf 4026630152) (lf 548875) (lf 548875)) (lf 64324987297813) (lf 6510321741) (lf 109964249595968)) (node (node (lf 3422724115) (lf 1071986461069115404) (lf 3422724115) (lf 3422724115)) (lf 11658630518499585720364) (lf 7047028777) (lf 954855485616750620)) (node (node (lf 33537050976269) (lf 1044928579018129450) (lf 33537050976269) (lf 33537050976269)) (lf 57729259970569) (lf 16577880247) (lf 7600896314765679738910)) (node (lf 90068884532266470469812234) (lf 1728707) (lf 3309941) (lf 7822338321638029361206))) (node (node (node (lf 7158066364012550996100) (lf 127550328635400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1499191) (lf 1876131) (lf 116561319559252)) (node (node (lf 83418980840616371454885892) (lf 9002749779680795328532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819325087) (lf 15772246187) (lf 918834384642424860)) (node (node (lf 352291) (lf 104465953177660) (lf 352291) (lf 352291)) (lf 15772262603) (lf 2023663) (lf 7527109343968265453608)) (node (lf 59926403915789) (lf 729111) (lf 98966985670684) (lf 954875276826345536))) (node (node (node (lf 2617319431) (lf 101166075904012) (lf 2617319431) (lf 2617319431)) (lf 9076653868811560468630) (lf 7852564549) (lf 7822230218754297856024)) (node (node (lf 3691192343) (lf 8707628904894762926116) (lf 3691192343) (lf 3691192343)) (lf 97926681079912863791333380) (lf 16040943823) (lf 954873077803057180)) (node (node (lf 6641602578041397330052) (lf 1062977062656868412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 3984911095072614285324) (lf 3162383) (lf 7527109346167288709164)) (node (lf 7449600039) (lf 1630359) (lf 878301993499017246) (lf 116011630624780))) (node (node (node (lf 42333143932939) (lf 12348522508) (lf 42333143932939) (lf 42333143932939)) (lf 102816351084699) (lf 7047274535) (lf 756691601501437980)) (node (node (lf 13745371906056) (lf 1062939679261327396) (lf 13745371906056) (lf 13745371906056)) (lf 8412670172895966150788) (lf 1108019665060905138) (lf 6862999530218191224862)) (node (lf 1384489) (lf 13893189830) (lf 3350935) (lf 837768493180338228)) (node (lf 133603213631667) (lf 761931) (lf 837769597188259894) (lf 116009885892650)))) (node (node (node (node (lf 1204357) (lf 81369229328392) (lf 1204357) (lf 1204357)) (lf 99517816152213) (lf 6241755165) (lf 113260637044800)) (node (node (lf 12013756563) (lf 91264834125838) (lf 12013756563) (lf 12013756563)) (lf 35738356244535) (lf 128108541542600) (lf 837764092583575580)) (node (node (lf 414364153013288972) (lf 8560145027595900534826) (lf 414364153013288972) (lf 414364153013288972)) (lf 3837319128084159954952) (lf 7986913385) (lf 918821190502973470)) (node (lf 1053936882281627786) (lf 64327135043605) (lf 107212584484888) (lf 927843783054721082))) (node (node (node (lf 2483101701) (lf 1062957271447273480) (lf 2483101701) (lf 2483101701)) (lf 105015777091763) (lf 1892515) (lf 711652308303462424)) (node (node (lf 99516071190661) (lf 101165002358804) (lf 99516071190661) (lf 99516071190661)) (lf 4362584124) (lf 7315693645) (lf 900822184887795740)) (node (node (lf 1400995) (lf 1044939579503476798) (lf 1400995) (lf 1400995)) (lf 15772246155) (lf 3187075) (lf 918826688061112360)) (node (lf 11611234469) (lf 974919) (lf 107214866432028) (lf 116554675683392))) (node (node (node (lf 108862792450183) (lf 90165322481676) (lf 108862792450183) (lf 108862792450183)) (lf 101716973658265) (lf 16443580645) (lf 7822239225953552613400)) (node (node (lf 3691175943) (lf 9002812838871671652388) (lf 3691175943) (lf 3691175943)) (lf 125907840344261) (lf 7449976913) (lf 112156629106716)) (node (node (lf 8412526040113556504708) (lf 1071961172301447230) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129756131049668) (lf 3293461) (lf 918828887084367916)) (node (lf 1417385) (lf 729173) (lf 107212987432990) (lf 116009885581326))) (node (node (node (lf 9887652997285959254020) (lf 5369200652) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 102816283967642) (lf 15638257863) (lf 837756396002066460)) (node (node (lf 12416393365) (lf 101166210318374) (lf 12416393365) (lf 12416393365)) (lf 4899528711) (lf 7852564565) (lf 7822230222052832739358)) (node (lf 57727112224777) (lf 44535523156041) (lf 3293509) (lf 954862082686713908)) (node (lf 8929061900174174208146) (lf 614427) (lf 927848737836482614) (lf 101167015813170)))) (node (node (node (node (lf 1204359) (lf 91264834125832) (lf 1204359) (lf 1204359)) (lf 134702591025317) (lf 794719) (lf 116561319460928)) (node (node (lf 29139004497941) (lf 127550328635406) (lf 29139004497941) (lf 29139004497941)) (lf 35738356211743) (lf 1925227) (lf 819754091852234780)) (node (node (lf 423372451913875478) (lf 1062942977796210730) (lf 423372451913875478) (lf 423372451913875478)) (lf 127556839325892) (lf 7919698008) (lf 7822338308443889827870)) (node (lf 33538124898341) (lf 134705007206597) (lf 83567380529176) (lf 918836585008037946))) (node (node (node (lf 4630618117) (lf 134148203872264) (lf 4630618117) (lf 4630618117)) (lf 105015777091751) (lf 1990819) (lf 756688306724732952)) (node (node (lf 810731505810817156) (lf 1044916484390387732) (lf 810731505810817156) (lf 810731505810817156)) (lf 565315) (lf 15906726061) (lf 102261024309276)) (node (node (lf 88255274414894044227608610) (lf 1044939574134423612) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 59928820162629) (lf 3178761) (lf 6715425585324827770924)) (node (lf 129753983303844) (lf 1777875) (lf 109964249595932) (lf 14160461832))) (node (node (node (lf 9740205152082650513412) (lf 91263491948556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 101717040758936) (lf 15906676933) (lf 7822257240352062128152)) (node (node (lf 12282175639) (lf 855774093315112996) (lf 12282175639) (lf 12282175639)) (lf 125907571875973) (lf 7382859880) (lf 6862945487022662680606)) (node (lf 100616656707719) (lf 1695823) (lf 3309861) (lf 819754092523339828)) (node (lf 63225878470707) (lf 6510288921) (lf 837764099630121004) (lf 950352990869733412))) (node (node (node (lf 2080497675) (lf 134148203708428) (lf 2080497675) (lf 2080497675)) (lf 35738222026781) (lf 16577781927) (lf 927828389891653660)) (node (node (lf 3959660571) (lf 1044926379995037734) (lf 3959660571) (lf 3959660571)) (lf 13490512007) (lf 16443662517) (lf 7379517371482252951582)) (node (lf 12416524455) (lf 5436465225) (lf 3195235) (lf 837769590544482358)) (node (lf 33538661834773) (lf 1810635) (lf 107214866481210) (lf 127557510299752))))) (node (node (node (node (node (lf 548871) (lf 116011630723140) (lf 548871) (lf 548871)) (lf 33538661720085) (lf 120960373571738) (lf 109955995140131)) (node (node (lf 5301854223) (lf 130849266335756) (lf 5301854223) (lf 5301854223)) (lf 35738221977629) (lf 860261) (lf 837761893560287260)) (node (node (lf 12550627475) (lf 855777391849996330) (lf 12550627475) (lf 12550627475)) (lf 1646665) (lf 2023543) (lf 837756396404949022)) (node (lf 1044936279962468516) (lf 6510223433) (lf 3285391) (lf 927841584031465526))) (node (node (node (lf 1597579) (lf 12348686344) (lf 1597579) (lf 1597579)) (lf 1098979476296319124) (lf 1925349) (lf 112163273048140)) (node (node (lf 83417800140907063963435012) (lf 6567779561946705330196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228309023) (lf 15906726059) (lf 837769590141796380)) (node (node (lf 1294488) (lf 1098979476094484530) (lf 1294488) (lf 1294488)) (lf 5302231115) (lf 2007261) (lf 819747495453573160)) (node (lf 59926403964941) (lf 9002984002601856041108) (lf 89620801110044) (lf 954873077803057216))) (node (node (node (lf 13221798021) (lf 81367887151116) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651925142) (lf 7047258149) (lf 7822194189957278826520)) (node (node (lf 1237015) (lf 7010528450110397169700) (lf 1237015) (lf 1237015)) (lf 46734412161093) (lf 1957999) (lf 6442975260)) (node (node (lf 99517145063557) (lf 127550328799292) (lf 99517145063557) (lf 99517145063557)) (lf 3394561239868911419404) (lf 3195149) (lf 819749694476828716)) (node (lf 7449600043) (lf 2023635) (lf 810737553727979550) (lf 116010422517772))) (node (node (node (lf 11476885643) (lf 1044928579017981964) (lf 11476885643) (lf 11476885643)) (lf 33539064487979) (lf 9003074085041038983332) (lf 954846689523925016)) (node (node (lf 12282159239) (lf 1071946878650122276) (lf 12282159239) (lf 12282159239)) (lf 7822338331541218279556) (lf 7852679219) (lf 774706001621647390)) (node (lf 1035927981128999074) (lf 4058707078566841466894) (lf 3309875) (lf 7379535397975390371892)) (node (lf 102816485367955) (lf 14564368537) (lf 107214463828020) (lf 116010826154026)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107756703023112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101716973740197) (lf 6510321693) (lf 112161125400640)) (node (node (lf 10403094675) (lf 90163980304398) (lf 10403094675) (lf 10403094675)) (lf 11658617006051033448476) (lf 7047028777) (lf 92365419511836)) (node (node (lf 270231922305826828) (lf 1062942977796046890) (lf 270231922305826828) (lf 270231922305826828)) (lf 57729796874249) (lf 2023655) (lf 7822257243650597011486)) (node (lf 129205167038635) (lf 1990867) (lf 3252619) (lf 954863183003811894))) (node (node (node (lf 1089541) (lf 129749620326408) (lf 1089541) (lf 1089541)) (lf 531458844581576726) (lf 1925351) (lf 83567178907672)) (node (node (lf 99516071190675) (lf 765693304540315668) (lf 99516071190675) (lf 99516071190675)) (lf 12819292319) (lf 1071986469458493610) (lf 954863182198259740)) (node (node (lf 417827) (lf 129754720993340) (lf 417827) (lf 417827)) (lf 13758980235) (lf 1958079) (lf 7822257249148155150376)) (node (lf 59927477723149) (lf 680007) (lf 100066497314844) (lf 112156629106752))) (node (node (node (lf 2617368583) (lf 90163980304396) (lf 2617368583) (lf 2617368583)) (lf 101717107974313) (lf 7852564517) (lf 6863008534118911098904)) (node (node (lf 2080563219) (lf 8781415881189735350308) (lf 2080563219) (lf 2080563219)) (lf 97926681115941660810297348) (lf 16040911055) (lf 109957605818396)) (node (node (lf 8412526040113757855906) (lf 1071984262045827132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 130305886871749) (lf 3178773) (lf 7822257251347178405932)) (node (lf 7449403407) (lf 2023575) (lf 837759151492251678) (lf 14160625676))) (node (node (node (lf 24740957888517) (lf 104465953177612) (lf 24740957888517) (lf 24740957888517)) (lf 104466155454634) (lf 7449927719) (lf 774706000279355420)) (node (node (lf 48380189523988) (lf 8707908128071660404772) (lf 48380189523988) (lf 48380189523988)) (lf 1630279) (lf 2007157) (lf 810734798640676894)) (node (lf 22542605918217) (lf 15973605578) (lf 3195205) (lf 900818886352961588)) (node (lf 6863008549520194945170) (lf 761883) (lf 878304194132918326) (lf 1044951123436044330)))) (node (node (node (node (lf 1335429) (lf 90163980304392) (lf 1335429) (lf 1335429)) (lf 134702322573477) (lf 14832804045) (lf 113254932701248)) (node (node (lf 7748434236364146507923) (lf 93462515236878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362592315) (lf 128108541542568) (lf 94562295316508)) (node (node (lf 414364153013239820) (lf 8707718980185845383210) (lf 414364153013239820) (lf 414364153013239820)) (lf 128106595147973) (lf 64878971519064) (lf 927828389891932190)) (node (lf 8633913990596238000266) (lf 4280059004650550607940) (lf 878304192119652376) (lf 954865381221597242))) (node (node (node (lf 4630585349) (lf 127550328799240) (lf 4630585349) (lf 4630585349)) (lf 101717107957927) (lf 1990891) (lf 6715371531134182948888)) (node (node (lf 117108257235077) (lf 1098979474081218580) (lf 117108257235077) (lf 117108257235077)) (lf 4362584124) (lf 7315497005) (lf 918836583665713180)) (node (node (lf 1466531) (lf 127555697705040) (lf 1466531) (lf 1466531)) (lf 8634004080183119200394) (lf 3252619) (lf 927833887450071080)) (node (lf 15906218155) (lf 581655) (lf 10939269148) (lf 7822338331533634011208))) (node (node (node (lf 40134925950983) (lf 1044925280483049484) (lf 40134925950983) (lf 40134925950983)) (lf 833265998702641304) (lf 15638241477) (lf 819738701508034584)) (node (node (lf 10268893331) (lf 101166076100644) (lf 10268893331) (lf 10268893331)) (lf 112713432342661) (lf 7449944145) (lf 113256140750876)) (node (node (lf 3691323431) (lf 1062957271447371844) (lf 3691323431) (lf 3691323431)) (lf 129757137707210) (lf 3178789) (lf 927836086473326636)) (node (lf 1409192) (lf 5973385241) (lf 900827138461597726) (lf 950352989795991572))) (node (node (node (lf 9887797112474035109892) (lf 127550328635404) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 855786745484361882) (lf 15638257831) (lf 86865713807388)) (node (node (lf 14563877013) (lf 101166210482214) (lf 14563877013) (lf 14563877013)) (lf 5302181895) (lf 7852433461) (lf 810734800788160542)) (node (lf 11342766245) (lf 53331750412365) (lf 3342661) (lf 98962489475124)) (node (lf 8929061901273685835922) (lf 1007643) (lf 100066497658934) (lf 116010422599730)))) (node (node (node (node (lf 1335431) (lf 93462515236872) (lf 1335431) (lf 1335431)) (lf 134702591025301) (lf 778319) (lf 10939531328)) (node (node (lf 46731190542357) (lf 129749620326414) (lf 46731190542357) (lf 46731190542357)) (lf 4362592287) (lf 7315742763) (lf 837768490630152220)) (node (node (lf 423372451913875470) (lf 1071950177185169450) (lf 423372451913875470) (lf 423372451913875470)) (lf 1044953874296258756) (lf 7785480280) (lf 6715425583125804515368)) (node (lf 24741897609229) (lf 134704470204565) (lf 107212584779800) (lf 927843784262795322))) (node (node (node (lf 2483200005) (lf 90162369511436) (lf 2483200005) (lf 2483200005)) (lf 135802505339063) (lf 8929278100447367282850) (lf 6641602569237720039448)) (node (node (lf 954846693886673028) (lf 747687702123823140) (lf 954846693886673028) (lf 954846693886673028)) (lf 1614019) (lf 15906676941) (lf 109955995140124)) (node (node (lf 88255274378863047984037892) (lf 1062953972912341052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535388872717) (lf 3211529) (lf 6862999537914772619308)) (node (lf 4228210727) (lf 1777863) (lf 112161125400604) (lf 14160625672))) (node (node (node (lf 9740205152083657170948) (lf 101166478606348) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 101716906541208) (lf 15906676901) (lf 837753100017549336)) (node (node (lf 10671546515) (lf 882795691481989156) (lf 10671546515) (lf 10671546515)) (lf 125908377247941) (lf 7382859856) (lf 756691603112132638)) (node (lf 127005875314855) (lf 61028197556295) (lf 3162407) (lf 7379517383576880857140)) (node (lf 92487031319405306755432466) (lf 729161) (lf 878304193461829676) (lf 116009483075620))) (node (node (node (lf 43432789794827) (lf 1062953972912341004) (lf 43432789794827) (lf 43432789794827)) (lf 33539064504365) (lf 15503777959) (lf 954849988058529820)) (node (node (lf 3959676955) (lf 1071947978161913894) (lf 3959676955) (lf 3959676955)) (lf 15503843527) (lf 16443547861) (lf 7527091324072197799966)) (node (lf 15637749927) (lf 6510223439) (lf 3309923) (lf 7527109351664846848054)) (node (lf 64325524299827) (lf 1810587) (lf 900827140340645946) (lf 129756533555308))))) (node (node (node (node (node (lf 155659) (lf 1062965523690389572) (lf 155659) (lf 155659)) (lf 64325524299813) (lf 1810525) (lf 109962102112320)) (node (node (lf 9961593097067773902854) (lf 134148203872268) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 35738221912093) (lf 860233) (lf 92363272028188)) (node (node (lf 12550627467) (lf 882798990016872490) (lf 12550627467) (lf 12550627467)) (lf 57729796874309) (lf 974903) (lf 7379535385880762466334)) (node (lf 1400875) (lf 696403) (lf 3178869) (lf 954863182198341686))) (node (node (node (lf 1335443) (lf 107756703416328) (lf 1335443) (lf 1335443)) (lf 1098977826827436180) (lf 1990885) (lf 954876383787122766)) (node (node (lf 83418980732527781374738436) (lf 828752501322055700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015911309471) (lf 16040943819) (lf 100059853537308)) (node (node (lf 303139) (lf 1062947375842558002) (lf 303139) (lf 303139)) (lf 5167996939) (lf 1941725) (lf 7822239234749645635624)) (node (lf 33538124849165) (lf 9003002017000365523092) (lf 107212987154460) (lf 109957605818432))) (node (node (node (lf 107763146588293) (lf 81369229328396) (lf 107763146588293) (lf 107763146588293)) (lf 9076626847213796245654) (lf 7315693637) (lf 6862999526919656341528)) (node (node (lf 2080579607) (lf 765702101975515172) (lf 2080579607) (lf 2080579607)) (lf 46734143692805) (lf 909415) (lf 918844280247222300)) (node (node (lf 99517413499013) (lf 129749620490300) (lf 99517413499013) (lf 99517413499013)) (lf 3984857050227617071116) (lf 3244301) (lf 7822239236948668891180)) (node (lf 7449436175) (lf 1728663) (lf 878300893987373086) (lf 14161477644))) (node (node (node (lf 13624500363) (lf 1062942977795899404) (lf 13624500363) (lf 13624500363)) (lf 105015911276715) (lf 1892455) (lf 83569326686232)) (node (node (lf 6715326495144419672198) (lf 1098968476816998436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8412634141899923931268) (lf 16443662515) (lf 7822194193255813709854)) (node (lf 1035920284480454790) (lf 131405532717255) (lf 3244349) (lf 7527109350565335220276)) (node (lf 133603213615283) (lf 14564270233) (lf 927848737702264884) (lf 116009885728810)))) (node (node (node (node (lf 1106053) (lf 5368807432) (lf 1106053) (lf 1106053)) (lf 101716973740181) (lf 6241820749) (lf 112163272884288)) (node (node (lf 12013707411) (lf 1062939679260966926) (lf 12013707411) (lf 12013707411)) (lf 11658630518499183001628) (lf 128108608430249) (lf 810742494416699420)) (node (node (lf 414347110381682700) (lf 1071950177185005610) (lf 414347110381682700) (lf 414347110381682700)) (lf 3837319128084159971396) (lf 2023607) (lf 837756398552432670)) (node (lf 837764100167843978) (lf 1728659) (lf 3187075) (lf 900822184887844922))) (node (node (node (lf 872488965) (lf 104458973855752) (lf 872488965) (lf 872488965)) (lf 531454995955236886) (lf 1990887) (lf 918817891967795224)) (node (node (lf 117108257235091) (lf 801722101559345172) (lf 117108257235091) (lf 117108257235091)) (lf 105015844192414) (lf 1941613) (lf 100062001020956)) (node (node (lf 1351843) (lf 130854232637500) (lf 1351843) (lf 1351843)) (lf 15772278987) (lf 16510730430) (lf 837761896110571560)) (node (lf 486421748125089828) (lf 679959) (lf 107214597963804) (lf 954876376337989696))) (node (node (node (lf 11208417415) (lf 855774093314916364) (lf 11208417415) (lf 11208417415)) (lf 101717107974297) (lf 6778560549) (lf 819738699360550936)) (node (node (lf 2080563207) (lf 828760198977306660) (lf 2080563207) (lf 2080563207)) (lf 97926681115943859833552900) (lf 131407344877774) (lf 927853678659469340)) (node (node (lf 8412490009117514285188) (lf 1071986461069115452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 130306960629957) (lf 3227925) (lf 837764095133827116)) (node (lf 7449600015) (lf 1108004269683425430) (lf 878304192522305566) (lf 129756532932620))) (node (node (node (lf 42333143932933) (lf 104457765879820) (lf 42333143932933) (lf 42333143932933)) (lf 104466155454618) (lf 16040927463) (lf 810734797835190300)) (node (node (lf 48380189523976) (lf 8781713118765142343716) (lf 48380189523976) (lf 48380189523976)) (lf 5302198343) (lf 7852679253) (lf 7379508364282998194206)) (node (lf 57727112241189) (lf 15973605574) (lf 3227973) (lf 918833285130879028)) (node (lf 8929061901273753084066) (lf 1007699) (lf 100066497396790) (lf 1062965521945559082)))) (node (node (node (node (lf 1597573) (lf 882795691481792520) (lf 1597573) (lf 1597573)) (lf 134702322573461) (lf 1810645) (lf 113262784528448)) (node (node (lf 1220629) (lf 93463857414158) (lf 1220629) (lf 1220629)) (lf 35738356244511) (lf 128108541313192) (lf 900814488306286620)) (node (node (lf 1302559) (lf 882798990822244394) (lf 1302559) (lf 1302559)) (lf 128107668906181) (lf 7919796328) (lf 954849988058808350)) (node (lf 1053944578863022218) (lf 3394597273064513765396) (lf 83567178965016) (lf 102261024358458))) (node (node (node (lf 1409392645) (lf 129749620490248) (lf 1409392645) (lf 1409392645)) (lf 101717107957911) (lf 1925315) (lf 6862945483724127797272)) (node (node (lf 117110136316053) (lf 1062930883168141332) (lf 117110136316053) (lf 117110136316053)) (lf 532542) (lf 13429720636300764741676) (lf 927843783054671900)) (node (node (lf 1351717) (lf 129754720993360) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 3293443) (lf 954855485616947240)) (node (lf 130303739125925) (lf 974871) (lf 13086752796) (lf 116009885581320))) (node (node (node (lf 40134926082057) (lf 1062939679260966924) (lf 40134926082057) (lf 40134926082057)) (lf 101717040857256) (lf 15638241445) (lf 837753097870065688)) (node (node (lf 10671562903) (lf 1062950678135930916) (lf 10671562903) (lf 10671562903)) (lf 125908377215173) (lf 7315726417) (lf 6641584558137745408030)) (node (node (lf 3691307015) (lf 1062977062656868432) (lf 3691307015) (lf 3691307015)) (lf 1062970472097464516) (lf 3227941) (lf 954857684640202796)) (node (lf 1466419) (lf 6510288969) (lf 927848736225869854) (lf 116008409333780))) (node (node (node (lf 9887797121270128132100) (lf 129749620326412) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 35738222026805) (lf 16040911047) (lf 900806791724777500)) (node (node (lf 972878684850667668) (lf 855775192826740774) (lf 972878684850667668) (lf 972878684850667668)) (lf 13893181639) (lf 13724904574675183108148) (lf 6863008537417445982238)) (node (lf 101716168335525) (lf 5436465229) (lf 3318163) (lf 7822347327737772490804)) (node (lf 1482805) (lf 4501428942933141831706) (lf 107214598307894) (lf 14161477692)))) (node (node (node (node (lf 1597575) (lf 882798990016725000) (lf 1597575) (lf 1597575)) (lf 134702322458773) (lf 778271) (lf 13087014976)) (node (node (lf 46732801155093) (lf 127550328799246) (lf 46732801155093) (lf 46732801155093)) (lf 4228341815) (lf 7449960491) (lf 98960341893148)) (node (node (lf 12819095707) (lf 8707908131370195288106) (lf 12819095707) (lf 12819095707)) (lf 127557845983430) (lf 8255332411) (lf 6862999535715749363752)) (node (lf 59926403964965) (lf 9003002018649834406084) (lf 927848735823216664) (lf 954865382027067450))) (node (node (node (lf 4630683653) (lf 93461307047948) (lf 4630683653) (lf 4630683653)) (lf 101717107859607) (lf 1876069) (lf 6715389545532692463640)) (node (node (lf 954862087250813074) (lf 747687703466000420) (lf 954862087250813074) (lf 954862087250813074)) (lf 1630403) (lf 15906676909) (lf 112155286831132)) (node (node (lf 88255274414891845003001860) (lf 107757508788284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 59928820162573) (lf 3293449) (lf 810742495222071340)) (node (lf 2886000655) (lf 2023641) (lf 113262784528412) (lf 116008409006092))) (node (node (node (lf 1138699) (lf 93462515236876) (lf 1138699) (lf 1138699)) (lf 1531963) (lf 16443547845) (lf 900803493190172696)) (node (node (lf 12282159251) (lf 90165322678308) (lf 12282159251) (lf 12282159251)) (lf 117111747289221) (lf 7382827088) (lf 6641602572536254922782)) (node (lf 127004935774343) (lf 4058707078566841499718) (lf 3162411) (lf 7527091336166825705524)) (node (lf 102816619602099) (lf 5973286937) (lf 94562295316515) (lf 116009483239460))) (node (node (node (lf 5301723147) (lf 107757508788236) (lf 5301723147) (lf 5301723147)) (lf 33539064504349) (lf 9076870068535266164902) (lf 86867861291036)) (node (node (lf 10671579283) (lf 101166478753834) (lf 10671579283) (lf 10671579283)) (lf 13893165191) (lf 16443547829) (lf 7600878300367170224158)) (node (lf 12416524453) (lf 53331750395977) (lf 3178861) (lf 837769592691966006)) (node (lf 29140480991253) (lf 1728715) (lf 927848738104918074) (lf 116011630624828))))) (node (node (node (node (node (lf 286731) (lf 129756532932688) (lf 286731) (lf 286731)) (lf 64325524299797) (lf 6510321749) (lf 109955995164736)) (node (node (lf 1204243) (lf 1062977062656868364) (lf 1204243) (lf 1204243)) (lf 33538661785629) (lf 860201) (lf 918826688060915740)) (node (node (lf 837756402512576650) (lf 93463857561642) (lf 837756402512576650) (lf 837756402512576650)) (lf 44535120437257) (lf 2023667) (lf 7527109338470707314718)) (node (lf 3959791659) (lf 1745107) (lf 3277173) (lf 100062001102902))) (node (node (node (lf 1597587) (lf 5369200648) (lf 1597587) (lf 1597587)) (lf 1098979476296204436) (lf 1876163) (lf 113262784675918)) (node (node (lf 83418980840614172431630340) (lf 738671706776043540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12819325111) (lf 16040943787) (lf 900819985864507420)) (node (node (lf 319523) (lf 1098976173398392882) (lf 319523) (lf 319523)) (lf 13893214411) (lf 16376496348) (lf 837761893963087912)) (node (lf 59927477723173) (lf 974937) (lf 92369915805724) (lf 927853678659469376))) (node (node (node (lf 1006706695) (lf 765702099425329164) (lf 1006706695) (lf 1006706695)) (lf 9076653869361651826838) (lf 7315693605) (lf 810731500105793560)) (node (node (lf 1677910023) (lf 8560054952304818077732) (lf 1677910023) (lf 1677910023)) (lf 55531042086981) (lf 909391) (lf 927851479636181020)) (node (node (lf 125906229502117) (lf 130849266335804) (lf 125906229502117) (lf 125906229502117)) (lf 3984911095072614334476) (lf 3293453) (lf 819749696624312364)) (node (lf 4228177935) (lf 2023623) (lf 819744752982736926) (lf 14160461836))) (node (node (node (lf 111062084173963) (lf 1071950177184858124) (lf 111062084173963) (lf 111062084173963)) (lf 105015911276699) (lf 7047274567) (lf 954846690329395224)) (node (node (lf 1253401) (lf 1044925280483409956) (lf 1253401) (lf 1253401)) (lf 8412670170696942895236) (lf 16577880243) (lf 6715425577628246376478)) (node (lf 1035927981061849222) (lf 130855776895174) (lf 3309885) (lf 7600896326860307644468)) (node (lf 102816619585683) (lf 119311240331416) (lf 107214464090164) (lf 950367284923760682)))) (node (node (node (node (lf 1138821) (lf 5368823816) (lf 1138821) (lf 1138821)) (lf 134702591025331) (lf 6241820701) (lf 113254932676643)) (node (node (lf 12013723795) (lf 91263491948558) (lf 12013723795) (lf 12013723795)) (lf 1564735) (lf 128108474212521) (lf 819749693805658140)) (node (node (lf 414364153013288980) (lf 1098971775351881770) (lf 414364153013288980) (lf 414364153013288980)) (lf 3837319128084159971336) (lf 16577781943) (lf 900806791725056030)) (node (lf 1053944578930204834) (lf 1744981) (lf 3219847) (lf 918836583665762362))) (node (node (node (lf 1409359877) (lf 107757508788232) (lf 1409359877) (lf 1409359877)) (lf 531458844581478422) (lf 1892547) (lf 954846689523630104)) (node (node (lf 117110136283283) (lf 9002812830075578630164) (lf 117110136283283) (lf 117110136283283)) (lf 4362584124) (lf 7315742797) (lf 102258876825628)) (node (node (lf 1368227) (lf 134152767569980) (lf 1368227) (lf 1368227)) (lf 13893197963) (lf 3162371) (lf 900812289283194920)) (node (lf 486421748125089804) (lf 778311) (lf 102265520603164) (lf 113256140750912))) (node (node (node (lf 13356032135) (lf 882795691481792524) (lf 13356032135) (lf 13356032135)) (lf 101717107875993) (lf 15906709733) (lf 7527091320773662916632)) (node (node (lf 3691241495) (lf 801730897652367396) (lf 3691241495) (lf 3691241495)) (lf 117111747322053) (lf 7449976937) (lf 954875276826345500)) (node (node (lf 8412526037914533249156) (lf 1099008059235991612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 120960038027460) (lf 3277077) (lf 900814488306450476)) (node (lf 60475958411278) (lf 6510288981) (lf 89620801388574) (lf 134154579509260))) (node (node (node (lf 42334217805837) (lf 107756703416332) (lf 42334217805837) (lf 42334217805837)) (lf 104466155389082) (lf 16577798375) (lf 819741997224149020)) (node (node (lf 48380189507592) (lf 765703200144965670) (lf 48380189507592) (lf 48380189507592)) (lf 6912811079) (lf 7852679221) (lf 7527082316872943042590)) (node (lf 57727112241161) (lf 130855776895174) (lf 3260741) (lf 927840484519837748)) (node (lf 8929043885775664726162) (lf 1007691) (lf 107214598045750) (lf 1098994318964588586)))) (node (node (node (node (lf 1138823) (lf 90165322481672) (lf 1138823) (lf 1138823)) (lf 101716973625493) (lf 1810637) (lf 116559171977280)) (node (node (lf 46731190509587) (lf 104457765879822) (lf 46731190509587) (lf 46731190509587)) (lf 4362592311) (lf 128108407095464) (lf 94564442800156)) (node (node (lf 423355409148067854) (lf 1044928579018293290) (lf 423355409148067854) (lf 423355409148067854)) (lf 118760746303684) (lf 7919796312) (lf 86867861569566)) (node (lf 1417261) (lf 4280059004650550607892) (lf 89620398735384) (lf 7822338323837052616762))) (node (node (node (lf 2483134469) (lf 130849266335752) (lf 2483134469) (lf 2483134469)) (lf 135802102669491) (lf 1925283) (lf 756688304577249304)) (node (node (lf 117110136283269) (lf 1098959680723976212) (lf 117110136283269) (lf 117110136283269)) (lf 532540) (lf 15906726093) (lf 954865381221548060)) (node (node (lf 88253503491431971867082756) (lf 1099008063799459948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 42336231399437) (lf 3318163) (lf 92365419708456)) (node (lf 15906218149) (lf 4353854988144442130454) (lf 109962102112284) (lf 14161477640))) (node (node (node (lf 9740061028098481635332) (lf 1071946878649925644) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 101717040857240) (lf 16443613413) (lf 7600896311467144855576)) (node (node (lf 10268893319) (lf 1098979475154960420) (lf 10268893319) (lf 10268893319)) (lf 117111478853765) (lf 60480388137040) (lf 6715371534432717832222)) (node (node (lf 88859811120682653817520134) (lf 1071984262045827152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 129757137707204) (lf 3260709) (lf 94564442964012)) (node (lf 32439284441139) (lf 794713) (lf 92369916002344) (lf 1098994317488193556))) (node (node (node (lf 81000834017453136196747268) (lf 130849266171916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 35738222026797) (lf 16040911015) (lf 918821190502694940)) (node (node (lf 2080612379) (lf 1062940778772791334) (lf 2080612379) (lf 2080612379)) (lf 15503794375) (lf 16443662549) (lf 819741997895434270)) (node (lf 128104447402149) (lf 53331750412361) (lf 3162467) (lf 954862083492184116)) (node (lf 33538661834789) (lf 1810643) (lf 102265520652346) (lf 116011631575108)))) (node (node (node (node (lf 1204363) (lf 93463857414152) (lf 1204363) (lf 1204363)) (lf 828761849185206420) (lf 106994141370981130044981282) (lf 918844288233209928)) (node (node (lf 46731190509573) (lf 130849266335758) (lf 46731190509573) (lf 46731190509573)) (lf 34638576148511) (lf 16040960235) (lf 900818886352863260)) (node (node (lf 104464276209814) (lf 101167015624754) (lf 104464276209814) (lf 104464276209814)) (lf 127557845983428) (lf 8255266875) (lf 810740296198815784)) (node (lf 33538124898317) (lf 8117540287063797563540) (lf 89620398997528) (lf 918844280247222336))) (node (node (node (lf 11074183301) (lf 4026646540) (lf 11074183301) (lf 11074183301)) (lf 135802102669479) (lf 7852597349) (lf 6862963498122637312024)) (node (node (lf 954862087049461892) (lf 828755800930730020) (lf 954862087049461892) (lf 954862087049461892)) (lf 1663171) (lf 15906480301) (lf 113254932676636)) (node (node (lf 88255274414894044026257412) (lf 1044942872669356092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 59928551661581) (lf 3326217) (lf 7822230229749414133804)) (node (lf 7449436199) (lf 1777815) (lf 10939531292) (lf 116009482878988))) (node (node (node (lf 1006739467) (lf 855777391849848844) (lf 1006739467) (lf 1006739467)) (lf 34638710399027) (lf 16443547813) (lf 918817891968090136)) (node (node (lf 10671546503) (lf 1044925280483246116) (lf 10671546503) (lf 10671546503)) (lf 125908377182341) (lf 7248609360) (lf 6715389548831227346974)) (node (lf 127005875298439) (lf 3468348217263261270030) (lf 3244331) (lf 819754094670823476)) (node (lf 100617462112403) (lf 729113) (lf 94562496806956) (lf 950352991003951142))) (node (node (node (lf 2080497671) (lf 127550328799244) (lf 2080497671) (lf 2080497671)) (lf 33539064438813) (lf 1908841) (lf 810740295393411100)) (node (node (lf 10671579275) (lf 855785095679164458) (lf 10671579275) (lf 10671579275)) (lf 15503777927) (lf 16443416757) (lf 7822239229252087496734)) (node (lf 15637749925) (lf 5436448841) (lf 3244397) (lf 900819985864589366)) (node (lf 64324987412517) (lf 1728667) (lf 954870335869190202) (lf 129756532932668))))))
set_option maxRecDepth 524288 in
private def p16269 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a6c149869c80ef0604413880d02122674408404b8e3e1c7413c867e800714c440b8233103208c4416822900060004099816d0272012c0f8805d803e06ec0e4881f12da20da025c531102e04942a9858d0ab60174419816d063e012c407405d885a10940c084928013000c00081330a62205c09281ed03d61394043808d10722044225803b0412001609f85570b06153c4d24003904e14c40018816800314c440b88270002000e0d2880c800309842988817024a083c41c844b03ea0834408803b027e15642ba85710aae160c2a785550b1615142bf882702661eec40681090006001440c800102da20cc02e81f30022009c043808f01520e3c1c8882f0012114c173831508de10ea004c42300120cd4174405d8a62205c107883908960834408803b0f7608d411b849706060c541654005826608cc0f9801902c100064068003041a2044413810904c214c440b8125041e20e422581f5007604fc2aa858b0a8a154c2c6855b02660004002805d08ca11a42358833106e25fc0ca832f06d20bd424a405d826614c440b8125032a007c0f9880f0452012c0ab4005901a207c0308070800320341068811104e04241308531102e04941078839089607d401d813f0aae160c2a785550b1615142bf85530b1a156c004833500e210d42118531102e00ec09981250002001403080a9103e0e3c1c884a7105e20dc174846b0022055c11481f2801312642988817089601dc030881f094626a2001c20d1022209c08482610a62205c092820f1072112c0fa803b027e155c2c1854f0aaa162c2a285530b1a15dc0998169030205e41258833103207cc2348011004e021c054838f072220bc001842309320ba419a8077001213b420f4003872220bc1c781090a62205c092844b007604fc2aa858b0a8a017403b833505d2116441a84ed0005098609981f5041a2044413820f1072109421984e1136e05a40c0883302f2206414688350a62205c092844b007604fc2aa858b0aca151440681090516017403b8335098206cc40f8261105a06fc295883680bb017403089ae851b14c440b844b101a000e2988817024a00ec09f85550b16133c41b84690aca15142a9858d0aee156c084828b051a26ec0018001083e12bc03b49bb8a62205c092831f052214ac41649b783ea08344088827041e20e40f08531102e0494225803b027e15542c585570b060964073854f0a8a26dc40649b985f200a24dbc1090146001403849b5885a109424942cb905e0ae41c882ca827304942258205027126ce02f8070936320bc4cf82e8935f065440f49ad87c20f32410c1f5025e14c440b8827130607dc1028821107208cc27289589357041408180288a87163c2a149a9896a20d2297c52f0015269e2728838934b028c4d1c0e704ad26861f083a0933f0d341a584028a6713d405485330b112676078825a84a703c4129499b85760ba24ccc04f0799265e2c6855a932b04b40218461029d264e236849293171284201456181c6091a298c5310ac2208a1abc173025a262c0a6842108460d5a4c5c00d001e05942158190931311cc249457d906a207c2b6c4a30321157641681c7101d154615d804308c20b9229bc2bb0086118417345338a6e15421abc165002e06421a8c35707f20d42298c12d036e06c441a8827101a207c4c98533105e1184298898b029d14c6299882f08c206dc41a8827101a06c440f89930936065c0fa856d102214c4410820b1045151e2ba85468a6300d408482bb00c204a413180890312157429885410a9601dc0548335071e0ba22b6c217104514ce40681b1103e01840db8835093604a44138197088a0cfc299856d1042098c0c4855d0a6215f425a456d80720ae41088213102220e4084839100ee0b342a2858b0ad914ce4068039036e20d419f84450572209c0d8881f1326018424d8129032e04b44c5814f084a117c41c84b50afa15fc29885330aba15b40c482cd04ba098c1c88821131220424c9c061093604a40cb812d002200ac0218145007e20bc40882b9088a0cfc08480770a82151429885330aba15b40c482cd04ba098c1c888211072161627281f08ac305f40968991105e1614007802b007e20344088993029607d41058219104220e4413812b0112138c1c881090152152c298856103b60974131818d103d264e01f8811101a00ac00782b9025a108c21e845b08be20d441c833f07220b342b685330a8a064440f8061034601dc08488268b0b05f44c8882f025a05240a681f5042e082c10c8423087a20444108839104e02241c8812b09c613d42c285310ac2076c12e8263031e207a4c8c12d008611840a6498f888e00ec09f498d895201940c9498b82fa208a4c4c08d03e1261e0de880e930b129c0c84983902e209c1018810930301942014497892e108424a4315862a0c4c1e6497f894e13324bec96b023e03fc014431f88d2055a18cc31f07760c62252c4a5080525ee1f280f492f303fc0334977881604324bac32f06dd25ce17a8971864e0da24b7c2f506d925b6253819492d7036c07e811e92d309d41584967896e12ec21d474d8e9a1ae413b86968e9b09e4142874c92cb12e425e843a92c70ae41c18381059125861ef851692bf0a644ad495d89a613444a4495b819e04624acc08d03dd213e092813a902b205401b803110152056427802d1029) (q (ReplayFast.packedGroup 6 0x278e0ef809293c3117417249df898e0d824eec32306bd276e1d28551044d273e00585788003000429882208c83273c3aa86410d261d5c20583df13b603ac1d983b50a2e1464275847f090a270c3a782c107c2151413387510ea60c8c1a084cf06b9276e20a83df012a02642c1873d0e9e13fc1f0854c939f1a4c32087570816026c1ef83950582270c4dec3df137a15fa4e1c47f090a0c643a7456182b215822c6c58d0a25160e2bd8583058213ac1d2454b8a5e152a2c7c04308c205422c6c3b10619160e242851a8af712144e1457786460d722bac04105c915ce22982e0893b0374014439388361272129c40704a5076e10389ce814704c4051411b883a046a095c12b03b50b2615c82c8859b0ae4166435f88360d7a1b1c3850725045e20e811686c3106c1b1435d88360d7209ec41b06c10496092813c826f049409b42658b1e09922b5c58f0ad515a62b485728a7b15d429e454f8b06153a20fc58d083d14be2c6852e8a9316342a4441f8aee107a2bcc57b083d09962bc841e82af049c0ab40cf819e046200fc265031e10cc0c6801f03e115161f084130a892766282896085ab105416a41eb826607aa2c2c1330b09275e23b897e92db04c44b64151825a05420a7c12d029d0b8615d82e085cf0aec1734093871a024a0a5c12d02950536096814c829304b40a44167825e059a0c6c13103190596097816482c704bc0b14161825e05821d2c38707490e7e1c3839e87470e1c1d14333857e0cca171c2bb05c50b9615d82e486030af41804195826206520c7c131031d064e0988192832304c40c848178a62205a0f8c13303e107ce09981f283df04cc0f745078a0e13a24c6c13113190d5e0d8835693ab0bdc1e649d3864e0d4a16ac38709f60b524e8c2f50799273e10488d2939b0a8c3a149c587be015424589c49397141428b4479881e026c23c4557825a155a4e4c4c30a59271e13c82b6938b26f4076449d89ae0d74256849c93870c341d8851893830bd41b449bf8a0a146205ac3e301690e561c283948233107408c49bd876a14624ddc2ed061d26de161830c9363028408749af882e10543a882c30ea926a61c0838306f61d443a789730ea5257e1fd85268a6b10744af400b801615d429a49a1854e268222bc41d08ad02d627f80b4930b04c44c243a1870e10541d049a7820a0cac20149a585360ad22b6c38309b90ea60ee8220872f0e1404a839681df04c42b640e981de0ea407449a3870a0f4405084f3081e0e5a2a2c3870a8908d61c38234934307744ac499d87ae0e76282898e85ab0b541ce498f890e14624c3c387082a13fc4d0457f87a615fa05ac387082a02d24c1c4170a4d256e04d810e92b3093411f4839854e20e205bc3df01d502be05b80af005120e607088378202047a41ac0f904fa0264087482f882a149a416c3270805208e05680289043089c119822490330a0c15b481185060ac2159c2790565203e279828c8f77103c165c09b05951c761fd826c8cff0a4c1584269854e09a22c5c5070a1610ea1d0c3e30741161e14b82b48aff026c075457d81ee1074151895a8ae309e42b2c291056102d605a83a08abf0f6c2aec4850a31156e1c584028aaf11540a5455587b203aa274c38b09d1154e154852c8a9b0e1c1d04545859e0e72270c327069d12761908354892b0e1c1ce447b893e04e20f5c08d03d511e607c8279021d115e062811884c30314130438f8986137218fc41d05420462174c1dd04d90b2e1e9828d870a0e5a134c1dd0485099e17a831c84c3107414a80fb0231094e1c283cf072d08fe06c850d048508d620982cf073d07b623d8479079900160978255047e0f3423d8004831310cc21b809103e105b62278492827f11442494139889e1302000c0011045028e251818e80e3113c02ec47302f6124a002c04f02c9000600082310466157440c40018a62205c02e88350002069c4134001904e14c440b880d006e00140b688390896000412e8133024a04e409f85550aae162c2c185650b0e0a2c084807110220e3c106895909c213d202ec00100ba09a4133881f014620b20b6c133041e13940f740a38382203a047c5750ae101c60848811041a03c405e405d800209742988817024a023c0cb81b3104e207c406803700c2028c0c4849d106e05b4419805d0aaa162c2a281d100e104e60998531102e07d410289a703dd01c62988817006e04e4038416d830204ee2278992814714c440b8037024a157c2c5855500ba20cc09d81f5041e028a09dc181000a04cc4da81ee82730424408820d04a5023e09987bb011e128c0c880650a4a100a054c9970aa5023e40f808f130e2062051c839089604fa047c17903a5017629888170886049409f813b1042000a004c42508661302002c01f000a209c0cb81330a62205c0cc81a70af900162988817011a204401d800103c6024404380270022097409287bb104e260c004883500ba001441c8457051615942c585550a9a04fc054844d071e26c2002c531102e00ec092844b000901de17b831c8013023429889831022209c00081e3010e268c2988817024a263c2ab85830a9e00ec02e80a2800705b440c4001904e0004099800303d60234408800900bb0424406400384662064118882d000204cc001883900ba1612001c827046220b40008531102e0814001883300ee) (ReplayFast.packedGroup 6 0x14b21edc3db06c52a4e06c824f01e9292e17a8a4a952313f427c843a951f02541134a8d890e0e9a545c98104de2a2625483328af315e401c800a950f0b0418649b9857a26e2542c24b0ac12a0e242876a9503150c29d4a7f89660d1a53ec96d037129ee275852e94e729cc0144a7989f612f42934a77890a0dfc26e4a7586ea020c2584a7381c6056417e805094e324bc10188d6884f109c217849093ef27dc2484a6f81b2091a4d4c043135129b610b814f807e053a535c03f14c529a60a0822690bb21741104a67811a07c221bc429086e13020b0c16102c601340f643e980ca06521a4c2f906ed0d161a283e90691276e27f89da94cb0be418e4a6388b60542530c45f029d297e17a837694bb0f5c20484f314b1296e1eb89e8946f0bd451b4a5985860d8a4c0c98104dd276e2a683e113b527fe21189fe94af12b427585268963131c06f44af852a0ad2132c4b1095e099252ac2bd07120f32529c4b309b5078e0f18a5181a6024a527c0d700a12936099812f0489292e18e83170a37114c4cd45158b5a16ac01443a78a2a0e9c28d4a498b8e172401449df84ee0aba04ec3df013a277a2f4c50d0bd114be1ef852e901f0f5c4074a3b894628ea3a1c2a705d103b61ef80ec854b0a943a144e789ce10cc21684cd0a590e56203839485ab0f8416a4a4783ca141a503c36d06d60bf450349ad8706137a1bbc38713590d761bb82ed06b909a62868268948b040420b8402926f0aec15e83e1062d235649b892b040a2352462c2bb057a0f9418d4865918a2192521c135033a069c42a4a4187120af451fc50d147d28362048373141928fe06c83cc947b03841234a3b8366130251cc60d0586186251bc32f06d128d604d839494670f7c4df4a31826604c41384a2f88e6058a095c4e3025528b602c853d0ab1159e23b81628a8f151c2b340dd81560372515c083023528a623b816482af01240ab4a2781ee25da512c5690a7d139627281ee944719742a2865e94430ecc08c4a1b8946116c0da84c09193105420b899a918b231446e819b10e123160cf819910a121964838861034a231242ec227011a07ca0cec865119221740ce884a9193068c50d486590ea23840cd890a90ab21540cf81a511912156432819910a9287e0d1894492270f5c28b45e98bd217ac2c5487b943e2884489819f10f528860d081ab10bd287e49d8903034621b2435c8ff1252067c43546218c420e0c1c0861e8c4318841bc8626943b121c38d414b88be052a50dc1a911812866253818e87d70f5c4c7411388b6052a085c10b07d6044a50bc03f00860e7a50ac42f086a1332509c46d0922284621184cc941f1d8c2aec3d70ab92836191834694131254504854c9417153424a808d1413010405c4a07865e00a2502c401023d08d61f08234940710ac24849cd87be2732500c2fd06d127fe219850093fb03144e149fb81fa100a09ec0c90aa9037e191813c81b7037c06d446788ce273a4fcc45f02a1199e1eb83d107be199a4fbc47108de0f324fac407051903ae06480ea93bf13cc206828c939b12144df441f87be14641da80ea8183003c0c840b7819202da05ec40b083d004606080110179270e04c8554935f026c2aa475789d627623aac2bf08051d4e1e5811e8ea312a403281908e9f03ec150811a8e870404174448d891a123c21d445781f60a8422b46e38996132421d469388b20b92320c0f70231163618083cc86bf0d7c08b457b86560d521e3c3c7063900063ab858d000215ec1cd84eb07ae270c28d457b8c8200042c686930eae02cc20a83e3092a15ec3a883810582102c29384ad08b20d0417284c106420c8c24f87530bbf0bd41b3457b8c8200041f18415092a0b043ab83d70a8a1d3c1c1857a8b1b1904000841507c61d5c1cf854d058213ac1eb85df0e9e0e0c242858c8bbf1d5c00083d7082a19041f1854d09d6074c28b85050e86177612780d912f514be243851a883f03dc087432586460fd2188c40106a50c3e22e82e685e30bb42bb407b880e0f3c161839480af0b9c22c835280031d5c000874f0eaa1a4c0e9816900ae02541e78407072a26bc16187510582190409086e300f613843a942c583d213a202bc69303a61d5c000874f0eaa05a41c183cf080e190407385df0bba277c02b8751058a0bbe1dd83c901e9015e24282c306220e541b1830d005e025c27884ed05e20bbc02b85390a5e107c0348325095e0d1a162c64102421b8c19a807b12e21d4a03dc48501ee0e0c1e7864101ce177c2ee82ed061a0c3c4e682c5008e01ec02b85390a7614bc2a1809700ea25da4efc641049e15742828742939b0bb44ef49a988c2266a1afc3b306bd1cf61b9857680031d5434981d300021d5a02dc9670a4d00064d4864102421b8c07b83cf080e268c39e825102d2039c4e68095051a0e544bb84eb09e20b0401c80010ea20cfc4e184de80030c0c19a82c9000215a429f805a939b190409086e301ee268c39e825112f6030c06c89cd02310a7e14f80fb019d272614789c893e7127c26049f1819215fa4f7c0e10a1a0aac12149ed8a1a0aac296439789d60e5a4f5c3d9013a203a4f4c0eb076a145a4f1c3290875078628481e109d1037606e89e293cf12b426d449d86560d3a076c0c901d9038e071849c8c831d5c4d48640901f101c40740db81b600a24f2c4ff0749))) (q (ReplayFast.packedGroup 6 0xe9e04d89f48747122406f82bb057a10d42888593074e107c27585170bfe0f8418d83a308fe2a9228bc43501be164c2d889f115ce17aa20fc3d701be0af44e589610bd6140c07083770bfe1eec2d843a78b2617ec24285b1057626f41d3841f0bfe13ac04a83a5882a0e92288c489086a037c06a83d70a22145c1d3850314aa0f9424285fa8a2310d406f83d70a22146428185050bd60aac50a852c8a23144423f88c50aba17ea2e9c4150ea910d61548101086a10bc26687528913037c2e68015004e008c00e85d1142a161c54a8a4887630dcc1d88576852312244dd42618816256a0b3c3e1082a0aec00a802702ce0e7a06fc0df0baa00541c48027057a008c00e89c70522145413084270b21098600a80270baa271c011801d052214541308ae70b490a4614882b4884f0f9451f41678bfa125206fc6150baa0acc2638621084e037c2428a1512ad037e310861f0566037c12e8435004610bc00e8195099a0a4c53a88e512a2174c15581668c2b175430a89c70b71185630a85c1082e0aec15f848506aa12b44d64615938e17522fec4ff017117961c482bd07c628fa2eac2b30baa166c30e837b0b7a0f5c12e85e507c60f9430482ed061a28e420b812112b917961c482bd147e17bc090829f0ba117562ea85e50be317bc2828a990c3917960738ae70245175615d847f090a0c6430445bd88fe121446286088b3b225444881bf113d0ba61e78a58833b290c0ce42058a96081445642b38c4e0acc2ce8435085e17542de82e901922ad42f845d58566048a174c2b30b3a0aec4d789c30aaa18942f28095082a2792159c6270c2a16f417485fd0ae217c457382b30ba92b9e21a842f156b13344f642e98c2a16f417487550baa03dc29a85f1156a26842f24ab58c2a0aec4d18ab50c4a02541f1839e8eab04043aa42e98b7a0fec20a86251346179417481210ba90ba630a80f70a6a17c41748acf851e0ad2555ca15152929c60708a5493f7105424a49f987d60ed42aa49df882e20b24d8c31d06320b4c4dc41e189f207824ccca1713f10eae4cc83aa93130e344fd4441806611022b3c2390acd25760118027020e1d524a5c3e3092904ae044812a8a6700b419d8440807b0e4401e808909c60804299494781b60f32157c285055d0436207809b0219249e20a8402923f10041fd8aaa916310041fd82d3069d053e22f814e88831104458491582020aa413748e5923606f447d48bd91ca22f40b788e691cb04d40b888e6903f2454184881e902b00cc40a48d18526277a467c38b03e1233614d829705261bd2452c8a512ba250c2678944914b251c4a584d51299076e45281db14e1081610288cc915f07ec2a548ad91a607fc48f455782fe155a2a7c40f1361058620b854e815300c40ab80a9109d0016002816091530a4c15a48a3809e05923a9c7530a592156558850d04de15844d5484784f22b3a255c3310955130622982e6893b0ce418382c8847b065c2604005847a0012101c19703a507f622a898883ef12740fe8203040a07dc457449d893a211c4728201119d211e0fc820711a1127645188a703f622a2101c1fd115a07fc45b41fd8412080c0fe8926833b067442a81ab0342211a1f9c03d014d00ee225820900760492166c3e508260b3c11a8371062e02b424e89b8814f029c1f982cc95cb022c0834a9987ae146208dc0f70235289651282c8925f0f5c2428512829f08740a74923808e00b402c48d78552040454c454b924624bc0fb88d6875707b42c640a58a960292192c41b08120c921adc3ab06b60fd2459c50d0a5922c618482c8914b22c44598205114912c605082871085079e1ba84b08207040c0f343ef879e0fba1f4c4a907d127a61ef89e895b30e341c581ee95370bec1b4473381061cca52bc38315b10d0654d8a5706812b8e195806695c30f944e8475587121d52543c48509ad29461c5850083cf079c5284393950e0e4a2b7c32706d5153e25f8526880f13cc4e543f38a9e15ba1f7c40706c50d7e1f983ef06bd0b7616e839e8b070f5c2428383154a160a56fc9730921279e1938adf06a6130c4f3436187660d8256fc3270bbd156e2ad843a91f30bac1bb48e79066239c0b588f895bb09fc3ca4adb890a26b256cc37b0f412b5e27983da95ab0bec1e64ad380820c5a568c76f04fa1e42567c27f00012b36275891295970a843bc4ac9861a0a845104ac79416141a553c27f154d2b161938a009393140c4e44ac387060e043cf4ac188b2266a55fc4ad13052af6261856d890a15b24f0c39f13c2153255dc417097e274a0f1c1e100b502ae05581e286e30f9405983709483036428682a7157214b41c3841507c629041e689ab08ea0c041b28402957304cc0978248956f09440c14ab5850602f2162c4f705892ace24384dc956304cc098826a93b70a1415b482f89fe20ba08cc41513b503160628118955f114c2494aad86e6020c06f4aab859e0d3a554c3e50639078e08181e280af015c1a74aa7882201bc08842b3852a0aca158c29b05612a9604a841e84d3092c134437185ae285c02242f186e20bc2551c29b14552a860c08496823303dc14d8118953f01a44e7429985320ad24eec37313b92a7624384850e5d0f6e20682c307b52a6e1e8840d06c5035e06b834895332a2c20149d58a1e275254bc38b0a120f3254ac50d054e) (q (ReplayFast.packedGroup 6 0x211c03582b101d901ae2fd822f049a07d442380d901ce03e4205871500020444087806b012a25ec3d1848507060a841eb864114420ed4065830d0a261124053422f845e03b414a82af0bf90a7e2fd80bd138e1c543a7808315761eb2117c3d70e2a0a842ff41d9817a14bc2b8829f0e2903b646886e4805f17ec05e802f0c86115c4e387150556086c3b8850d0a5a078420b80e10c32185c07681d30496091c23b896702ab0c4408f40ed882e12fc0e8852714f61cd2017c0bd0a5e18940fa864301920a744ec85050abe28cc07680b7133a08ac1178483005e07640aa84f50b1214f402c4643938e198a312c625043615c43b846258ae2198a297c9c70f0902f629780bd0c4a26943604625824219ea05ec0bd0a5e1894314c1210e1518964d28792817b14bc05e862913421894090862f90321bc2314c6250b0e048437f462582421c522fec8110e7d02f629785fb0bfa02f44d080f705362a8c408877515760abc39f40bd93421dc454a84c3022a18940008287017a02540e985dd0ada1e8a312c2a7152a143406c816109d627fc5468735049e091c0ad8abb099917fe08d864101060ed43d6851912e612143d145fd934a15f43c2452f8bfa14bc31186b68a5f17ec2ff86250f26105c4ed874b097e149c275852f03a21caa313c72b03a21d2a312c5fd0c4720e409145ff8bfa19643318123054a206432445fd8bf617f436085870d5517f62fe85ff0f0a276c3a2816109d614bc310c1d10e4917fe20b85ff0f26276c3a584bf0eae149a2ffc5870bfd187e14b822a8bff105c2ff82a9122a2764275852702c212dc2888615878a20da2ffc57d0e2917f631786510cc6199c4e589db09d6058432145fb8bf61c644d287a88bf717ec3cb87a9138e1b3a2fdc7a90b0e20e43c445eb81ce009a1eec3dd0bd6237c0d588528bd7069c0d4887287bb221c47581a512910a461ee80550521179e1dd83bd08f9178e15e82bf06ce0072060c0c1029917561c389268b030f8c2c045bd86fe0b0c1a24581882a163c4cc89fa8af70244083414b8432052a2a5c4c309b515060f284e88a6b12fc1a84413882615ea28bc3eb1566272415a40bb802202ec110410583221d440c78105080502f605e89a30f6102f605e89a30e290a8e4668517053a0a8c381451795961bda288c18f05ba0642284c25101e90ebe15483ae8593111401c82c8893b06dc29b899102fe0c72244c44302e2213a239c19b033e1f6a234c41706a5112e20b834e888f076c5338204815302a424b440d82b6091a19ec0d90756092218dc20501e207da181c29d04550016002824884bf114c22884948437102c41a41ff85261a42002c24f000907ee1c688ce826f04dc244880683f3093407a414f87fa0e1c1fb814e829304c41c583890946116c21d413786760cf2024c303092d00f602487d903fe01243ec83ff07160e343f1803d041607c40f7823104dd00f63f180490fb204dc0db87e50f820ff41c383f70fc2052410b82190fa61fbc084803d0fce053e1a989a8829301243ec81370fca1f840a483ff04e206dc3f687c107fa0fdc4ca87e706aa0cfc3b2876d07ee0ff44ca835504f21a820a4c0490fb207e40fd87d3029e1fba09bc0490fb204dc0a4814b04321f8a0a4c04903fe1f6209bc0490fb21fbc09b814903ff05f43f1414980921f640a487e2826f01243ec87d30fc605f44c887e7026e1fac2ab87c104161f943f08109007904de3e980490fb21f8c0be89910fce0e441e083b908fe0c6c3da87e706120ff41c383f70f821fa41a7833b0f6501263da87d1008e00c410d8303026e28b40244137826e1f8c0c081fe84371f8c55081378fd61ed401881710092156429e87e90616016402387d0809301240cb884f026e112c22181f50fde086c3f541ff8f6a0f041dc817102d61fac3ef849708e62abc18b40a988a60c5a024c7e303a605e43ef81810fd61ed4054844b0062097c0ff81250ab214f4024805906161fa212fc16903a504ae12e812a81531fbc29080a9093a1f9210dc38b070e1032054c7ef01521f8c00087ef0436083c3f083ff04e21f4c3f287c102121a4412f82b481531fb4223838b070e140422887eb0a121fac3f1800103a605e43da87df08d2161c054450982e21ed20ffc7e3070e07d40ff82090fc21f4c56c824f002112d624f84cc893b069c0cc87ec89370ee42014489867e200a19ec33d100910d61f28266840b0814456854a840b22bc102440d88a2140205dc08d017510260de81c511f50ebe080826c86b70ebc1ad43a7879e0e9a01ec44900790f4e1e98a3485d3111424e420188120ba2095c2010255101e0328a88868310341a041e3882e078a1d1c3f915150b760828980858b0f4420342b38a120b12047c49b011e160425a4149807e085c0a440df88260b7204ec5490a81009e08a8122803b037c04e801d004e04542e0812301ee0acc29a85f4856726842f285e7134618a2013c61d003b037c04e8115024600742da80230bde14142de8a98804726842f285e31346186200ec09d01be00540138023003a0a641598aab0a290ace04e83a30565037e04e80df056617e42d883a381060a6c08d409d81be02741d18600813b0e8c21a85a109120afc1c48a450ba6188c3148511054a02742f345118b8216842e98629013602dc2fa44358242122220fc09914b5) (ReplayFast.packedGroup 6 0x16429c853b132e15242b5815712c6110426d857704ca04a400381ce847f130c152882f095a136426d848707020744394422d821627b407082ab0a1a2ae40f481e1054a02ac116806b0f7613ac0b082b704f218043cc82f30f360dd411f824392be047a11fc2a50c02130c07082ab0a1a2ae40f084ad12ca135c23b84870562092c396422d821627b407082ab0a1a2ae40f481e1054a0adc13c882f095a13fc0b084c30c021e6426d82f30aa907a608580ab03d220e440c822d00d626bc4de847907a60ed423f82c10632283a116c10b01c207a44f684c310722064286822d056e09e42b68763123e297c1bb87650ece0bac39e422d82160384155811e83d3042c41c82428217271c08541df8156070e27584ff074e01aa085c10b015607a42c382b5051e070c0ef806b013627e40e8872083bf13fc4178161095a12f425c877b0bd208b20e1c58701560ad414781df01ce070c03589af018620dc09141c3956213fc4178161095a12f425c81c30b921bec2c5822d8702152c29641c38ba6070a0f4c10b0b0e17d42f9877d03be1c0415481c300d607a410ac0c3106d07a62bf80aa8387120c1c384ff082a20bc2b88161097a142c0e141df818a02aa0e1c49111ad06be0a0862082170adc141810b0b0e0744055871b143a27144fc8517137a1d6c04a838100d608d43ae410b8506161c3af40ab934a271c085859304b608b405585cd0b96161c37a80d9049a143415a828f0a5a256412384c303be11dc2b6870507ca06bc2b085dd07da00a410a8a370e1207441bd81e30dc2294c38341af8db207b424383c104e61fe2055c0ab0216268411640ab856a0a5c0f4810b0b26096c116823f0dbe0a1405586fb035e0e040e18a5281570a3c20b82d1015605fc2e3829f0ada1be41f289b1063a0f0416e42d18dbe0a7c2b686f912e61bf41bd88dd10e206a426d429f8986131c2b786fc847f07440f4c10b045a26840e982b5052e164c12d86d7151a145c275838102c21bea085c9a50215072613c82850e75042e40c810b04b60a7c33f86e88217269440c825b0b3e2a54261850d054e17142e1822d01b2164c2b686ed0392093c2ee823f048e02540f4815b03a21b74142810b00de1bbc20b896705a1072640c825b0b3e2a5426185930daa121c54681d3039213ac0b086ee8b3f269415b828304b6161c3734593934a0adc141827904b608b438686f31342164a252c4a50999164e2c3870089c313ac0b04291934601aa139c0a9132509a600785fe84b70484116424389c20ada116c22d024506be03781ae845b276c11641af896606ba116c22d0486096c4e3863e84b708b40e980e104d2206431d4243845a161c31e422d824608b44f682ab0a1a038455c824304e60adc13c82910b260784179865706f6145c0e886348487048c11689ed05560384139865b04f216842cf82930486078417981d1055e18e42438938848709cc32d822d05560a4c28681d101c2096c31c824312d6121c0f889b5126108b61398587045909ce13981228c4713ac54642739072188c2c381d10c6609cc2438a8d0986072427581610c9d188e2c386528823103c20885fa8c4302ec53445ff8656015a1d1c4010745178e2f18a06891300c424442c9867e0b221e9c40f07a50ba601982e881bf0f8c06f45fd854e21521d1c3fd074507e606c81f889231b8c2a9425f84be1242081c0ad020516362878ad48b1310ec27d82db1295001600282428ae3259441740df8166037a252c9ab094906260c484a48abf010c18c455586ea1e6a297c3f715c1087e10f822086fb0df44db450987fe047a27ac1ed0489138613c82830ed1124e0588145044d0e5e20b84e085a30d441a982d113c5087e1cb821e83db0f340f688a2891f02c4525448389f2291a1f6c0b10a11083607082ab0a1a0ac410682488797116418c401d803a29c44e083e6876f28144e04303830205ec158c50d055628f2139c2730aa50abe2368a11132509ce15483cb106d034e154810104e5006600c80d30b190a7e13c82830dd108ae216822a852309e41418644845b271c325422b886613320e7c085039d08961bc829083930e0426e406b80d6072411285870242269437f4225844a01ac0e4822b02422684317422b938e18a2112c9a500d707243d8806b02421c5453a87ad0afa1e1430c8617044a2a5426184cb14ee1e8c1f282f504560a7c133422b87ca0a9c54a824f047e07a4371848f04cd089638a8793017a0a840008641076a0ac20e4c1c90b0e072411689db04560e04112812310721d1428b8620845b0894311878a844b072411582250702145c4ed89c70c4d08ae0e4806b0456161c3c5422b845607240358123054a20643bb422b80d60724112c9c70f39072633182af0f0a141406487b100d627644ce89c30aaa13ac39a8771012a08943c987b100d60e0433185050192048c1d781d5045a08ac0e880010392294a112c0bd0002050411281d506050abe31187930f6201ac33180bd0002086c3b882af13da130c15580e103c2186430b82f30f5a0ec415842f38996132408f89651522257a158c3eb03a21cd2157c66308ae1c5214fc0a9092508be282855e83b322c44d540ed87ca292a068c06f14fd02f607c8aa680d702f401788a90d8100be0358121005d029e1f6851f139e034417983b680d7076405e802f053e)))) (q (q (ReplayFast.packedGroup 6 0x2a6448983e1087e120427584ef13f6282c5048a2305821fc40438323064a0d0c034806d014d01f641c89ed09861434070802f000e01f404c821b138627ac4f483b30f2613ac1c384150a96160c3c6854507c227443c785770f2101f64f684c30a1a038401780071346198c03e866114be15b432e407d800e00bc1eb89a30cc610544f684c305560384286837b023e01f432f82f10aee23e432e407d923e19741768485072500be00e80070c8e01f441c8007003a191c017807d8eb212444ec8a3313e202542758771000e2a0c1f084150a9900be003801d01c20aac4f684c3005e1dbc08f8401138215b43b5402f803a001c3b0801d13da130c003802f0eda02f41d8800107d6074438f402f803a27b426182ab01c2001c32383d9082e00bc03e891f023d01f61bd8a830ed6135c176835d095a0c3419082c106a900be19a806b005e0e9c27088468077105c4b883c1105900ce5668a08803b007401d803303860584040806b13e201f2040c4830552040451885d3010101f601d801d0066040451882a9038605841528483000e17bc03e806b010317542b883a30a16132c2a9407d81360202019c00707ae007401d82a50066193200ec07d003a00ec04b806b09fe058404f80b7012a04640e88258813f00ec00e807d012e01ac27f816103a209642c980950231025e04d89f1010307442c9407d800e0f5c00e864d007600ce1ce81d10c6d007600e800705561434296865500fa17dc2fc81e101c200ec0198793013627e4393824b0282042c0d78965001e29f203ec00709d613fc1d38792803b01f40e1801d006700ec0b082ab0a1a14b426180e115720784003882f095a12f404080330dc6295c26d4081800e059c5618a870c11007603e81c3055603842868ab90a5a078401d806b07a60b0400e808112ca090a040c2ab01c2143455c847708ea0ac4106824904160114028897c803b0afc00e407d800e166c15580e10a1a2ae429681e10076043427584fd0a42148c371866100fa13fc331407d800e0f5c20585990b2a14b426180f9070a0a341b1809f012e0b04087865f058e079c1d883250e7a01f404085130a3a147c233410f940a0d52086c2ab0a1a14b426180e102c2055c32f403b80760a9408080070002102c48a87510baa01ac0878a45022204d41c084b300de0d1c1f8810c826b001c4f887808223001c32f8381096601bc1a28a0d058619844e0865c821f0aa430a403b83a605a400380010972070c2c0810f04fe00ea087c0070a921de43c689f10aaa02da01dc0070002102c07c8261030e0444087806b105e12b405181ad121e04d401d88650ab2224c40d83830a7a248a2c0c4b90386074c003800101c2092c28689ed05622934261815b0b0209fc2cf45818bf2078c2c083810f1d167e20580f904c2043c035809509fe05cc41044b9800e12e432a4593800e27e4391458194a6136c55f878e8aff050c1134489876a2a6220dc4eb151d0b7e01689b283f713ec16f418f816a1602053c41b014d008e003802280330e3400c408f8346023a0c4c1fb031100ce1c381e10065063620b898d0146063c0c6806306aa108c00785d505cd0e961f2848885bf0b7c1d24561861a0e44497454b8a960e0c3c64549939a15b43bc84c313d912e60008187017a197c20b84b90cba152456d8661095a274a25cc4b90b2e166c4f38661098e136c256835304520d444c6832b05a6246c06d852b023d155604a898700d5152e1bd83810f2225cc3c74549898e15b229cc5c1000e187228bc787000e1ab2279c717000e19f226cc229023d12e61c1837b0cba25cc330402f805e098607c826089231d6405b86468913093406c80b101e903ee07d86ae88f3182c00385ba88e71c54003867a8883001c338440d8e1e001c33a43ed81ee1c0a188c42314050bce03586c0856f0c2c516848883bf113c4f9846d15be12d20dac1df056d030625181b508b60302168c8930336222a14fc29f10110a1614285be856f250c413830912790a7e40d819b10250a16003861a8507128c0824279800e1eba139c3c501e9099601e84730f8d096e46f88730336242211fc8d91206066c436417782ee07f20c8c197032108b64838a1f10e108a61fd8310842b206c41581a3101107a60de890a83bf07a449f830b104906ee0dd81de83d30c141838828837707a444781bb112507a60e381c111dd077e44b88f5037a240a0eac89b107e06a444541cf928a23740d4887081c7038c12241c980860d52074c8010ffa0e443ea40e78362129c0604073805a017c4918a8100e503263d587b105861e9204ec09d0d5e0a74352409d85260a5c3514085813a0212063c86911a6066c47e40c589e622da055c8e310ee066c48640078156031405580e70246031c06489db01d2001c4e385d90bb6161c3a082ab01c2074c0ef89ed0496130c08581e30e92055e1c084db095a090a085c50f081903a61548101000e02ac48a87510baa01ac10a89ae8193001c064874d056d03264ed8839000e161c3a340c7818e001c40c89db0db9031e40c8007018e072415b40c79072206400380ab056e0a141d7873903aa1414064861e80670f844ea8570800f02ac0738123021627b426181e9045a077c0b08115045202ac15b82790ada08fc03589af01361eec27684f1137a0f4c1d980c701d227e424082b90066) (q (ReplayFast.packedGroup 6 0x232c0d2886681a723a40d28880804b1f742014021877a0f1a00dc01b050a178401085970b6600744fe85ce8043006c14283d70bc204b409985b31346185c18d84eb1396000c2f6401b80360974003818b0042168c14a810c804309d400381030aca16aa00dc111000e04c40128013004204cc00d85af01a6168c14c85150006009a088c439025a00940098429026614040c580bf03ed0436003818b12d216ba081c50d025e04cc15580e1049103b60b0800081271084508404b85fa293a011c1a5118d007e025801f000e174400e8538803f024c0118415003d024e01184150096169415d8389057a0f8c4a580d509d60f3428180ec8097024c00380270096182424280230bca17c2076c9130a71007e0b3801f0b72160c29c4093934a16d2025c9370047008c02585b1115216d2025c04b004616d42c388390b59012e01185b5134a1692011c00701da183420b80070a7200742e8895d0126008c02540ed800e186429c801d0ba2024c0258007003a174407b838107a20e2415e8427004618242fc82c3090a2b22049c0070a72007401385d0809715f42f7401f8b36001c2c8401983720674000c019000e000200cc0190002007c14d866a803f000400c801f052e1a3a00fc839000207fc00cc2b5000100561d28086800b12cc05640038a1a03640018a4d049e04c40814003816a10541c383e30a1a036400c8a5f000a0a9c155852b002a007c57283a1073e177411a8521062a03b40f688a500da000c0258111000e043200fc015000a14ac28680d90032297c2f2801f00c606cc2a2806d070e0f8c2f2801f002a018c002852b0366143406c83a1054e02d407880930a0e13d412281d102e621942238001000e1a32049c24102790056002852b054e143406c801914be0b541f185e5003e00541c38a3f0baa0fa404989b906560cc40d9843b09d208c4120806d027b1674204890080db01b407ac0ad06ea035e13c86d2815b1eac00386d080db0dec0368381013f001c366409381b20f8c0568093046203d2002c50d0032035c06c8a5f0bca007c00a8415070e22cc252850d0032036452f88b3003e02d420a84cd0312001200cc3e30bca007c00a80b5082a0e1c51f80d904be006417e8a41013e056c261852b06ca100c002813d0122055a09ec387082a100c05a80ad15ca018c2c28a671296109409e8574800b02d428680d907c60e1c002413d816a10541a982db095a04f40c781d7000e079c0f581fb07061ac42068695052a08fa0fdc0070cfa1a5c14d823e83d721944a184850d29079e3a681e70706136a0f3c0070d6209d434f41d7800221940eb823f01be1a74423876083af074c1c1878d05421c3a0e9c79505421c5a0adc019002a056c05685e2836713ec27b8521095610ea0adc01907c6005420a856f13c1027e155897c8033007c05a838707c6143406c80190756027c41c82ab05620cf407881578b0a0e8204fc15b013e093c0ab81d282b70e1c1f18a3f003e0c0400b850d0032179420a81070baa0fa40ad83330b120e1c1f18a3f003e0c0400b850d0032041c2ea83e9082a056c19984f71296267c293415b8a1a0f8c1c3801f01b20eac00c80b5086607c4122824f0207056c0e9409f8a1a0364526841507c60e1c08182a7048e0b740f68159013d06be20a8a7882b702d420a824f01da06e4078815a8317178400385a882b714841d041578566007c20a8157026206cc0c5852709f6179421d415781b20f8c0ad8a5502ae0acc00f8965082a02d412780ed0371056e11d823704d5055e1538ab08167175c00385a6803f007c1c383e301b2275200fc50f085e10b400a80d907c602d405981d1049e056c0858a93048a299c00f85fc816702d420a80ed086210bc1f18387002a02cc1d089e10a4228fc17f813508d200a408181d307d206e206fc28704f60a0435740b3816a1054076850f0842005406c83e3070e074c09e80b3079a149c23a839b0826037a059c015084204f405a841501da02cc0dc413d882a148425f82e5129504d6195846882331b6c003866882231a1413a8682821b09f439340b387c60e1c06c858d080e143c218842f13aa0f3420189e105fe018c4114015802a03641c383e30a1e0f3423a8415142e02cc1d0810d001e148406fc42b03722a540ca4015870e0f8c06c800f0026005406f8415142e02cc0fd83a109ee0434088843b12ca06e4253836b082a0f8c1b8800d070e0c0451f4003917a239c00188168223044421d8965095206e2086c0d9021a093c0e9411188561634199410f821e20ec0d5888c821f069c0d28840821b0f8c05980f481db0f8c4ca8a1714c2252a061c3df131d02de1ed841b00f5029e10281eb03b5027e1c385e507c600a451f80b305dd0236113808d0441026e23a8376812f12142b0405b882e016a043c97301d9020616384f107dd01f6058857e80db0e041bd8611059a1e9a034cabd13d90076090801c806710041b5402f92d607c200ec02f000e01f400e80990436270c09e80c30ef20aa441b401d803a01f401780070c9a268c282866300d20aa441b896b077e10540194069800e00bc03e864d1346198c28283d70b36165c00e841500d2157432e83e105aa25bc4e586e309d62b1a034c0070caa1984003802f00fa19344d18663082a075c07c850507ae16642ca801d04ae102c2ae837b0cba) (ReplayFast.packedGroup 6 0x202a0f7c88110fe133c44141498526036a09bc0a100d504a6315801d0cc903ee07d80f907d903ee07d867282130aac084411389e60e040ab410d8d822b5c35e402f907200ba084c0e103dd03a61558122818f01ac35540c18e6e001c34540bf851e22cc15140a5821a08fa047c1e10311019e15e80c680c308c41a8405384e61cda015c02b00a60e1c1fe83f705ba14dc1aa85fb026e1f243e683390f9500ae01581b700c201543fc406180561edc1c382dd0a6e1fdc02983090f46001c364405582fe080a029c05300c206dc1c382dd0a6e0ff41fb834f0a42015450d803c80ab03a40cf87c900aa1ef2030c053025a06dc15f8173007e019c04783ff07fa0182047c17302fe06dc1e083c3029208dc23e4067878606dc1218211057e05cc0bf803f08b60b741ff83fd070e0f041fb8271029211f402b827480c3019c13c405587221f3a029c02b0ff6014c1fb8527007e0e1c1c6821d017d014e01587c507fa0fdc1c382dd0a6e0d5402982fd09d600ac05287f7036200f4015838705ba14dc19f808f00aa05fc0304055870e030434380550f6d030620882ca814b0fdc12483fd070e0b7429b83550fee0cfc037c62d000e197a030c7f70f6e1fe418482fe80a700ac16487c4805700ac029838b070e0bb2029c17d00560bf408981b6805705f41c382dd0a6e0ffc0fa82170416086417e81b7018200f4138802b000e042402987fd01d21f1c3f987d50f72112439a806f01121e8c02a83f280a7001c1c3819f04fe1f243de83910f2500ae22d814d00560ffc1c382dd0a6e04a40c2827104c61ff407487c70fe61f543dc82b90d921a24030808900a601540524263870e067c3e487bd0f9e1f0c1c882630d6d053e1c3814e85bb0e1c16e814f87820ee424e814e86030f041dc831c85ff1f1404787f6859306ac3fa408f888a0cfc04782c885fb0fdc29342ed88be1402084c7d70f9e042440042dd87820ee418b42cd870e294215ec2bd033e0b320ccc1990f7d043616e88c3034a043216ec23f033e043216dc2db0336067c45342db91560694450410d847e217c0cc884c8157043405540918122022c111410d821a067c0cc8856857b0af443442c789aa134c16342d58422299a13cc3c507820e3413c405187760efc02842d19102067c48c42c385a20b0a15fc45b007e053212dc25b10c606ac48e425b8342067c443402384b6008c0cf82be859b22fc42d81a511f90b1e444894d034a23b2161c83d1076066441f42bf8332214a15ec85b033221220eac2bb0d39008e0118862821f043c0ea42bb800e0aec4d2866c8577001c15d85870d310aee41c88a902e90a9e0c381d0853b0f541be40a783ea029a02dc13100b501f6128807c85171e8400386c6851308441214273803a1a12124c3b904e5016e236805a81bf037c0ba827f04ee1a720f8c787003a1a920f7c50d049106be0788122813f0e041bd809f035d072609e8007054d06be1c0837b0f4d067600386a282eb1a6c003876082670a2c003828881b71e5400386b881ab0aec11581ef0a56036c0ce829d122a14a4099801d12d607c406a8121035e05d41248256835f24544f7809d125223fc49080df04c61a6a06ac0d501c2095c04e886a833b08dc0d783ae81b714ac0f780db082e072206dc52b025a0a6c14e814301b6127c15d84cd08ea11dc4b5829681b704b4295829d02860a6c06d89150a5207bc099801d033a2a1404e887a853b080c0f7429781b609e6028802883df06c40db81ef028a14ac096829b01b613620f7c1d1036e26541a841af907220dc4b583c903de25c41154155852e0a743ca4133835e08ac20b852b02660af420b822b025a07240dd8477099a062c21181548393129c11b861504f105560dd8477099a0ca40e48173029904ce20b812d03f603b409982bf0536055422f812d077e036c0a28a170a010afe4b683e9002e003c07f8403078a0672099c3af042604ca15ec205122a20dc25383c504f108161028add0d8506be193897114020f24295811f07f606ba15dc3271402105c01d81af81fe06ba153c2a70da60de436542a787060dec363429b81fe2b8a0d7c989032f04b40148043069d052e0cb814a82b7065c0ad4001835e00020c6c1970319077e0cb81de8507065c1414295832e11ea0c7c197031d07b60f68000851b124c00040ef832e03ba082c19702090a1655d800084f714d40004279832e144209cc197027109d60cb89f284c3065c2c7425f832e155a123c1970ea109160cb8a628487065c53540a3832e028a004c197001108ee0cb8436846f065c50c4235832e2612089c197022508c60cb89908313062400041b7836e00020a2c145000105460cb8150836306c40004205832e1d320a0c141000105360cb814c8327065c0c941ff897a00020a3c147000107460e8800083f712fc0004125945a049202dc4a702cd007e00f805a81c7007c07141f7803e251a0f6c01f0ae1076600f81d883d7007c54840db803e036a0f3c01f0ab5078e00f81e283af007c53941cf803e26aa0dcc01f091906ce00f86e2815f007c05741a7803e162a0cec01f12f9062e00f89668313007c4b24167803e10ea014c01f005105860e780d381a6069c0d58850817302e4008804113f5056e4c2801882af1c440038676827b295c3d283790f5d04ce4b5883909c9044623b84b4821b))) (q (q (ReplayFast.packedGroup 6 0x1d40178073005900be4f68075005a12140278121025201e40208a13045600bc112801e805f1434155810301c209744b5811f01fe07d403e802902b22a14017810880f300b4242804f00f20c0c28682ab0206038412e896b023e03fc0fa81d700fb01f4153891080fb01f444c81c1121101f612e81d101be050c011407980ea0484094802d138a007a03ac075009e09740a482b480eb2b3c0168383090a1574281838f0a5901a6242802c809f01a403a804f000e00b411786ac80d320e4034407580d200b455e82a90a5a140c2ae4069809e001c01680db0aba141403486a2809f013c016822f107207c2039c22f03e1010602086be809f1abc00e80da805b00b402789a50819013e01680070b0e0ad4353829310721ac2016c6bb009e1dfc0168073000626843d189a30ed501ce0468027081900b6046840d0d761e34150874f01060a2c016828504fe061c0c6856f0a56240a016c6bb005a0234206804f0efe1e343a780830516115c32e80030f46268c3b581e1049a0a8432080cb076a0eb403f807901ee102c20c86070c0618143cf801b017a020402981b300ea2b340394075895a14940c4846505f60dbc19083f506820d1c28f851d0af101ce126828d12be019e06e85e280a713f40ff8147051a0b8c0e8821c809f1aec046857d081900b601687a4803f007c02789a50231013e00f858700ce20e4454804e803f01cc31b80c10d0a014c36d80b300ea019c03e804f05421d3c320873307660ed4001873513461c7c0f080150e5e2a74497829d09d61cc4044801e80fb1a14039863700ea019c4d0871f1346000c39a40758d0a014c2be86da80e7014c2f586da80cf1a040038722807b1af400e80ac806305240e9401b95860e041c18242802704b4098800d80ea019c006807302462454009803d003212ec00d88650392277c2b781b3023a078401880a4801b01d4033800d072e0724432400d80fa001c039807500ce0034011803d00320d2c4cf886502460a6c07e81c9140200a424285b680fb01cc033800d00ea008c01e801900fa0d2c4cf8865027a048c500829b01fa0274014407d80ce01f403a408d8f4a007435d407d872e04f4432407380ea080c033800d007a006429084bb096e006c05a807d156e0944173812f011a08841cb81a7022214b412080a7024201ca053c12f097612dc20b8483134e059c0ae802880cf01d4432800d0046019c26980aa80cf0064006807504060c641a5803d003614ac05289c102222adc0c1824b02462914018400d803201d40ef801900ea00340b6818100cd0106003801d0f5d003603a82030032148400d81810442023425b8431085a06e423880a7001a010409140a788de10b44f6855303e5010603a801b003214840c0804100e600f411384bb01b203cc4fb404180ea006c00c8521011a00f411384bb082e0ea44d38029015e02c407283e713ed003600d80190a420604113800d008202d4091400d801a006c00c85210302089c038841700a2293c24a80ba813b12143024089864e2a6a01ec03d04ca067c0cc4073855a0a8c052401b803601cc48a8089003200dc2908257014d0226090807380ea006c091833500ce219400c8255030203c40b480230a420e84063809d01120a7c161830b01ce01cc10440e7826e0b6c258409d83aa0aec375857d0eb1022614082870431006e044812300ea080c00d8179122a0aac06f81ba8037006c044801902460aac4b580370a4202e40ed401b80320eec044801b013a062c29081230a0e0aac4b884e6813b0efc0448075040603a4085408980ea080c127806680eb07ec00c404f8e4e001c341404d851e09ac151403783aa0aec00e8772806b00ac1414031813a001c00e815503e100b600386ca801700b4452882b009a00b44a4800b11c2226c02389450062080c00c824710ea00dc221803f12820c2c09287ff02b6003c0318403006a23dc0bc89d711aa270422e839905cd00d601a889a809b00b44a4800b11c205c4415402d8016006401684210846114402688f702f6058c0b28017032a24ac11c82330e3a149a026c89b10ea002c4708037005a10f42298941105605ac4a2803f860e0cec5128922805b226c02e88f7005a253401ac52b038e24ea016c1cb1135002e005845502ee00b447b400b806a22d44a4800b005a23dc0b98a6d1255002e44d882b001621d423089410612248c29d856b0a662512016c02d006a22d401f8089029900d6073817306ae07f44a4890b10ea00d4005889b00be20ac1018945038a0c2c4a68923145214ec026804f0a8615ac03a8533066a08fc4a040e791ee039c016c1d10059039e101808982fa24aa016c89b040606c40f4400b905605a444d887500be011c016816f12921154124890b03620d5c073823104be053447b894d1282003c01f812708d60ae445a892b0296082c4a789250892022427189cf001612642b1812b032509260b78949113605a40fe81bd11ed05be0b4889b02de24ac47b8357121607140de81c1129a23dc2b3893a8487001c362423f8aa226a40108376845b001c5684209841221e2020c041098100c601882b6836f01540db420990960824421421d892e118a10cc6a5058a0752063c06b018e11cc14c86c0834308b416881ab0342218210bc525050508461a5899f0baa0b7402b41f592da14b20d1c81d0346) (ReplayFast.packedGroup 6 0x1c00280ed0f1e007407d87030bee103c2be807f0ef201d406c824d0366051c0ff80b70a4e14bc016403b8986001c00e87030bee13f427c81b300ea0dec01ac083009d008606d8007003a1c0c28680138afa1de2006c0050312149a004c1d1000b00140048021034100160048005001a06dc01d8005006a002400684bb0abe05340b9817d00a200342af80130a420244059812315520bbc17b82890a0e062a01dc009000a003401d817f092d00ee0168021090a00ea01ac009000a0034010825f04c200fc0048005001a097c2af8244800b00d4002824504be157c01a800504c2097c0048021007f00fc0164005806a00140a18202800b00d422d814d02fe00240108005005a0b9401f4005806a116c0a6817d047a00ac002898b008614840484043806a116c0a6817f02e608f40158005131608ec059831901562b0201ac02100122192005c3c50a1100260028043006a010c004802101de018c123800500160a0a021c20300860084004816102fe05f40f781ab1269010e0108005094e04140158161000a129c082823500ca018c2ea80430456024c02d800f14760c0402b404380860014123836906d613241e081048087080c010804302fe2192021c02110ca010c17a826706320efc4b9823e808701a401d403f801200ec026819f103d00ee4a1887f033e245a010c03b0042006a01dc03b026a015402c8235007e00ec4c1802100860d4202cc05500760084006802d000a01f4021852680ab00ec09a8021016200340bf80608077148401d40438a6e13fc130403b8086008401d81c88087010c03c804308020084002844b04c208c40be8091032e2b140e4404388020014010806312f209a4055800c80430084101805500b2010c028c00d02fe0c642af80050421010e01089730406008402a800d02fe05cc0048013008601440ec405980420154006820302fe0c641308009000a274c1148527042609c402140558042080c0098005048e0d3c169805507720c04060817b094604d413c405580420014123828306a5010e102837b00ea09fc13b86be807f0b1c1ee4021800a02ec51b89c112de0024200832d046a14ac13784cb01be08141c0847903d6149c13a8295079500161fc8417000a02ec4e0801b805a006c1bf80ac800b149420a8417000a05844d480090a6206ac4a98021063202344aa402180aa0582002c03f082a105c20283f9000a1b0435e84b3068e16f426d8323005a130c2ef86be800b010c20b8005082e101402c80950041016600e8a2712ee055c1f880d0809b21f4406887f0632023201fc417007e0014021c525110100fe01f8007008500fe0038417007e055c004828104ee0754359804d05321aa2026c3fb0e85010e02183cf0042025420a84170242004401f806f01d61aa415288d10d65010e20a84170085008620a84170042010e2fd803f8966294c26f84c308fe14940f740218a4621c444288450a4a0e44069802110f900961f2802c804711c4236836c802f19bc00386f680171f2c0d280248013010c00b888b0046230400481bd11750026004800b00e20272011c017001612b40c281ac802f002404e80170016091c2518009089604e200bc023009a005c02182c303360024482844d102a00fc432404d907e0024005809d089e017442c81df039621da005c0170012010c40a800b009a058417483070ad214fc087804700460162026c86f0352236a021c00900aa0272011c1690405005e00b829f042a00240db809c802f005c3dc8216802f20240058009013a06a402a88128013002400580170042260c293800507f2105401183dd09aa0582011c51b0ae6003c0b0831302b60d9c04f4021808611844648526802f11740048017025a0984118804302e605f40bf821309fe2324187899b06a6229401081350a56091c06a80e3009a21ea00bc45d0012002c2918023002e13440b04023803204c40ad8237094e14ac03280630406079c082826d08da11dc166820f0305005e43b81a911c5002603b8459015e08f4051801700120b5c0168311090a008a004c459015e08f400b83870a4a028c03b898b04ea08ec004869307c214842a6808b12de029405c806d10c902961f08387016a048c07f8101016626e40fb850d10ba05e405240b381fe26e414b407788b202bc13a80a3046205cc0be8076815f028c00b82cf001a063c05740a3802e14941c38282802f116400b853705ce0b84007807981de003200bc0bd002e080c1a6834b093601e409884a30322028c06089a6802f005c1ff80bd069a12dc082800c802f116405e82d3029a005c0a8407791fa23c40df892c802f05fc010817d02e604b42908091018e01dc0c581e309d215041448017005203fc15682a31251005e2908091002e0be414b80b2818f0084063805180a22992063c1cf005203fc2958929054629bc091407980f209944cf40c187820e2c0dc831c817b116413a823d147626a425088650bbe02ee04f80f4816714840c5822303ca15ea058c311032102be01781228157063c09140a783660dba052c25910b9027618c81b500590236184802c81130bd401640818e26001c33c407f86e6020c55689dd06be0d6a03ec1b50342096c182830b034620c203cc14f133d01de2f3807680eb1ad4003879080e7143407089d0809f03dc1b0811680830ac41058108805f)) (q (ReplayFast.packedGroup 6 0x34044802d004e121c007801b00160efc021852b00a5003e011813b027e00ba006c007000a074400f800906b20dfc2458049001721fc419889d008e010402f80848013001c00281d1003e00241bf848b00162a340008005022a24cc4a184af035e20cc44e887f1172010410380448017002400281d100910026044800503a20454021801b011202a44c9802c8003001c000800f0012048c15580e113da002c08f84c308020bc401e801907760da2000c007006a0484010800f0012000c1798001090a00ac14e800d0766014418f400f800e00240028035001e009402189ed006e130c008803d0762030c01d400f806a0024286800f055627b407084c3002600f400580188027001c1c0857705d6002c1e6400f800e002401f80210246000c02d80d90112003c51f8a97003a004c1fe80a6801300e401a83d7073a0022003c03100aa161c00382b505260132029c05300b228140134055934a015202dca750079014e1bf838300a500a614783d709ba146426185030a59007600e8028800f00740034059803a02ea000c01d0001015e00e811280ab00740ab4031803a00c2029c01d0159014612e80fa809f097405f400d93420032026c8390019012e0ee800c808b151c0994043804a048a000c0010219010600082de807f00042d9403d80021afa01cc0010d4900de000862a80430004339401d803a0084017800503a2188c00f403580021b0a019c1530a2d00c600086bc805700040ea4015952a0032007c0890029003606d800d00ea0dec2638ab30013002400f400d8062003401585870022003a018c9a5005500b6044836c8057000435740298036146c00a402781120da2010c469003b00140fd401b863a00b200ac3170059004e16c802c800f1e0400386a8801f06743bc400d88821c0a000c0070026005400786eb000200d400d87170e06086c00186308003006c0028007002600542e7800d010200d415980008037004c00a8473000e004c00a800f0dd602844078716801f00540078122800300040d98a94801f004c00a80b508e6001c38b80350a1a0f3c12680d9081600340408005001e0074010801b007a02dc0fc848f0059008601a81e113420b540fc401d843e050401584f4801f00d40098015016a11cc12680070e2e003404083e5005a003c06e809109d60804013400f87ca00b41dc80050026005405a8473000e1c5c01a89a1049a0034040801d001e051408380b713be00f200ec3e5005a0ee40098007002a00d4006808103c2001405a84730e2e268412685cf003a023c014810713be00f4100802109d600be1fc85268053004c0038015006a003404081e1000a02d4239824d0b9e1c5c1978021004f006c01e402187ca00b41dd80b7028e029a00ec3bb002600540068081099625d400a80070026173c0068081006a00a40af804a803700141424013806a009c001800700261ec400d89a30ee5006e0038013004e00d44d087b10c36007400d8205050a1eac14281e1049a0364017802d00a60f6c0d984eb0066008200dc01d004e00d412680d9005e004c0038027006a093400e8005050a014c00d80c905c224f2010c005051a019a009c005003a0a1401a8027000601ac01089a300260a842448640805f0bd4043897b07ca2b4a009c035000e00bc1c0801302ea0e3c54a4013806a2684009402f80861db200ec00d01ae001c01a85eb0cc2000c3d6801d00ea0a8432080cd01ee00bc12680cb076a0ecc1e7838501b2102c3078613083a00c4513839504a600e4224804d09da02ec3d38337067e0fd428f8a9f0902131426b4031879e02544bd802d0392025a017c0070ede08b42a7401d801a001c01a80030f5a26844d1876e803301cc0174015803a00d400680d700230aac07083b7005d0036006837b003a00540088157098e15dc175803f005a0c8c01a850d024603641f2842706ee0fdc035834105820c5a008c00d002a00740038035000a07ec4c184eb002218c4001806b07de0b0413d401189d6007400381c3083e1baa006c04f01b6001c30d8359006a143401880e1005e0aac09089ed0252024c115800d006e026413e801900d6004428080c4803310541a4837707c2047c23a80ff01fa25fc25a8029142e0062006c359006a00c44f6822b005e03842868005000e186c006806b013607b2006c0070062048409483d3006a00c415580e1023e0fec003861b06b227b41158121025200bc160804108ee003427587ba80830aac070811f12d602cc020820d008900c602780db01f2001c38b80311455013e01a800710721c5c01389a100060a443b9403d800e00f40ab404393421e3a01ac005006a121c01d40358086001c01a8a33024204a2021c0350afa010a026c4eb000a03b2021c035001213cc4ce801e807f131c178403b83a2007a01ac035000e145c0f88017002a1e0c01d8781070217ac326843508fe0e3c4b7403b800e145c0f88017002a1e0c4b980358076005c07b802d000a001c28b801507aa17ac3c1864d050a1e0401a83b50c82045c0e68a768077001c0f8402188fe12140108026806b001c00a87830a3211fc2428021886a00b200ac37b098e00d2009c0b5000e036c00e870301f60084009852d051e046c06786410ef20ed40418075002a157401640138042036c003801d0e0600ec0f080128077036c01d80b500d6) (ReplayFast.packedGroup 3 0x281d1000600241578001000e0054027800a8003001400081d10006007c0078259145e23cc243800f006600a40054003800a00040e8800f0006001c12c800c801f002402c400d800a074400f84871265001e00281d1003e121c15580e113da014c1c7400382460006000800d024213cc00383d5090a26fc00b800308e6003c0098011012a13ac015824d0096088a003c12109e6015c01280090102131c26e800708fe0bac00d400d801a002a000c9a50001001e39e800680270804003401194ba001a007c07b000d0036149800080170ad40004009800a074400f800906b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16269 : (runProg 6 (evenMask 217) (s16269,get4 s16269 0) p16269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h64 h72 h78 h80 h87 h88 h94 h112 h120 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u24 := (R u88 Z1201 88)
  have u96 := (R u128 (R u88 (R u80 Z1671 80) 88) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u127 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s16269 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6594 u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1317,(R u109 Z2326 109),(R Z4536 u112 112)⟩,⟨⟨(R u23 Z319 23),(R (R Z7023 u70 70) u104 104),(R u23 Z319 23),(R u23 Z319 23)⟩,Z1530,(R u60 (R u56 Z2633 56) 60),(R Z5076 u78 78)⟩,⟨⟨(R u109 Z660 109),(R (R Z7591 u28 28) u104 104),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1833,(R Z2996 u124 124),(R Z5253 u112 112)⟩,⟨(R u88 Z1033 88),(R u56 Z2063 56),Z3816,(R Z5664 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6833 u68 68) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1355 u94 94),(R u113 Z2506 113),(R Z4604 u112 112)⟩,⟨⟨Z478,Z7189,Z478,Z478⟩,(R u23 Z1586 23),(R u113 Z2713 113),(R Z5119 u78 78)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z7689 u28 28),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,Z1890,(R u128 (R u126 Z3195 126) 128),Z5352⟩,⟨Z1104,Z2204,(R Z4104 u112 112),(R Z5754 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6897 u70 70) u71 71),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1397,(R u49 Z2525 49),(R Z4956 u96 96)⟩,⟨⟨(R Z511 u78 78),(R Z7414 u94 94),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1731,(R Z2783 u120 120),(R (R Z5151 u78 78) u96 96)⟩,⟨⟨Z920,(R Z7778 u94 94),Z920,Z920⟩,(R Z1964 u166 166),Z3372,Z5443⟩,⟨(R u23 Z1162 23),(R u107 Z2232 107),(R (R Z4172 u78 78) u112 112),(R Z6050 u70 70)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6965 u70 70) u104 104),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1468,(R u113 Z2558 113),(R Z5014 u96 96)⟩,⟨⟨(R u107 Z557 107),(R Z7457 u94 94),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1778,Z2893,Z5211⟩,⟨(R Z983 u87 87),(R Z2020 u167 167),Z3553,(R Z5598 u96 96)⟩,⟨Z1284,(R u107 Z2270 107),(R Z4430 u96 96),Z6406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z6722 u68 68) u70 70) u94 94),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1327,(R u45 Z2331 45),(R Z4556 u96 96)⟩,⟨⟨(R u1 Z414 1),(R Z7031 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1541 u62 62),(R u56 Z2647 56),(R Z5082 u78 78)⟩,⟨⟨Z688,(R Z7600 u94 94),Z688,Z688⟩,Z1853,(R u107 Z3041 107),Z5261⟩,⟨Z1067,(R u109 (R u107 Z2139 107) 109),Z3848,Z5681⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6851 u68 68) u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1360,(R u113 Z2510 113),(R Z4676 u112 112)⟩,⟨⟨Z484,Z7200,Z484,Z484⟩,(R u127 Z1614 127),(R u113 Z2726 113),(R Z5130 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7733 u28 28) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z1924 109),(R u128 (R u127 Z3242 127) 128),Z5365⟩,⟨Z1114,(R u43 Z2214 43),(R Z4138 u78 78),(R Z5762 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6936 u28 28) u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1412,(R u49 Z2530 49),Z4985⟩,⟨⟨(R u43 Z522 43),Z7419,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1754,(R u127 Z2827 127),(R Z5159 u78 78)⟩,⟨⟨Z930,(R Z7787 u94 94),Z930,Z930⟩,(R Z1969 u166 166),Z3382,Z5456⟩,⟨(R u23 Z1166 23),(R u107 Z2239 107),Z4208,(R Z6074 u70 70)⟩⟩,⟨⟨⟨Z256,(R (R (R Z6992 u28 28) u70 70) u94 94),Z256,Z256⟩,Z1509,(R u49 Z2579 49),(R Z5057 u78 78)⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R Z7475 u104 104),(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,Z1782,(R Z2942 u125 125),Z5236⟩,⟨Z989,(R (R (R Z2044 u71 71) u104 104) u111 111),Z3613,(R Z5603 u112 112)⟩,⟨Z1293,(R u45 Z2299 45),Z4470,(R Z6426 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6758 u68 68) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1341,(R u45 Z2338 45),(R Z4562 u96 96)⟩,⟨⟨(R u65 Z449 65),(R (R Z7089 u71 71) u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1573,(R (R Z2675 u120 120) u124 124),(R Z5091 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u142 142),Z7607,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,(R Z1863 u164 164),(R u60 Z3054 60),(R Z5269 u96 96)⟩,⟨(R Z1091 u87 87),Z2175,(R Z4052 u78 78),(R Z5710 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6865 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1387,(R u113 Z2514 113),(R Z4927 u96 96)⟩,⟨⟨Z499,(R (R Z7248 u28 28) u94 94),Z499,Z499⟩,(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),(R u56 Z2746 56),(R Z5139 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7743 u28 28),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z1936 109),Z3318,(R Z5374 u96 96)⟩,⟨(R u88 Z1122 88),(R u43 Z2222 43),(R Z4148 u78 78),(R (R Z5774 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z6940 u70 70) u104 104),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,Z1453,(R u113 Z2550 113),Z4996⟩,⟨⟨(R u43 Z532 43),Z7442,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1769,(R u56 Z2843 56),(R (R Z5167 u78 78) u112 112)⟩,⟨⟨Z934,(R Z7805 u104 104),Z934,Z934⟩,(R (R Z1992 u70 70) u104 104),Z3418,(R Z5465 u96 96)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R u60 (R u43 Z2245 43) 60),(R Z4216 u96 96),(R Z6118 u71 71)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z7003 u70 70) u94 94) u104 104),(R Z268 u8 8),(R Z268 u8 8)⟩,(R (R Z1517 u94 94) u125 125),(R u113 Z2604 113),(R Z5062 u78 78)⟩,⟨⟨(R u80 Z603 80),(R (R Z7522 u28 28) u94 94),(R u80 Z603 80),(R u80 Z603 80)⟩,(R u43 Z1793 43),(R u60 Z2960 60),Z5241⟩,⟨Z1005,Z2050,Z3639,(R Z5611 u96 96)⟩,⟨Z1305,(R u45 Z2310 45),Z4488,(R Z6493 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6800 u68 68) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1348,(R u45 (R u43 Z2383 43) 45),(R Z4568 u96 96)⟩,⟨⟨Z471,(R (R Z7140 u71 71) u94 94),Z471,Z471⟩,Z1578,Z2681,(R Z5115 u78 78)⟩,⟨⟨(R (R Z747 u16 16) u143 143),(R Z7619 u104 104),(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,(R (R Z1886 u68 68) u104 104),(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),Z5286⟩,⟨Z1100,Z2198,(R Z4083 u96 96),(R Z5727 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6872 u68 68) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1391,(R u113 Z2519 113),(R Z4947 u112 112)⟩,⟨⟨(R Z506 u78 78),(R Z7278 u104 104),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u49 (R u1 Z1688 1) 49),(R u126 Z2769 126),(R (R Z5143 u78 78) u112 112)⟩,⟨⟨Z905,(R Z7771 u94 94),Z905,Z905⟩,Z1955,Z3351,Z5431⟩,⟨(R (R Z1146 u70 70) u94 94),(R u107 Z2226 107),(R Z4156 u78 78),(R (R Z5994 u68 68) u94 94)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6950 u70 70) u94 94),(R Z164 u8 8),(R Z164 u8 8)⟩,(R (R Z1464 u96 96) u124 124),(R u113 Z2554 113),Z5006⟩,⟨⟨(R u107 Z548 107),(R Z7453 u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1773,(R (R (R u56 (R Z2862 u24 24) 56) u64 64) u184 184),Z5197⟩,⟨Z970,Z1996,Z3495,(R Z5588 u96 96)⟩,⟨Z1267,(R u43 Z2249 43),Z4326,Z6298⟩⟩,⟨⟨⟨(R u23 Z314 23),(R (R Z7007 u70 70) u94 94),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1522,(R u113 Z2616 113),(R Z5066 u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z7552 u104 104),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u107 Z1819 107),(R u126 Z2979 126),Z5249⟩,⟨(R u88 Z1020 88),(R u56 Z2055 56),Z3767,(R Z5653 u96 96)⟩,⟨Z1313,(R u109 Z2315 109),(R Z4516 u96 96),(R Z6550 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6630 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1324,(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4553 u96 96)⟩,⟨⟨(R u23 Z320 23),(R (R Z7024 u70 70) u104 104),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1531,(R u60 (R u56 Z2639 56) 60),(R Z5077 u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z7597 u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1837,Z2999,(R Z5258 u96 96)⟩,⟨(R Z1039 u68 68),(R u56 Z2066 56),Z3823,(R Z5665 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z6842 u28 28) u68 68) u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1356 u94 94),(R u113 Z2507 113),(R Z4632 u112 112)⟩,⟨⟨Z480,Z7191,Z480,Z480⟩,(R u23 Z1589 23),(R u113 Z2714 113),(R Z5127 u78 78)⟩,⟨⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R Z7695 u28 28),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112)⟩,(R u45 Z1892 45),(R u128 (R u126 Z3196 126) 128),(R Z5353 u96 96)⟩,⟨Z1105,Z2205,(R Z4122 u78 78),(R Z5755 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6908 u70 70) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1409,(R u49 Z2526 49),Z4960⟩,⟨⟨Z512,Z7415,Z512,Z512⟩,Z1742,Z2787,(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨⟨Z923,(R (R Z7782 u94 94) u104 104),Z923,Z923⟩,(R Z1965 u166 166),Z3373,(R Z5444 u96 96)⟩,⟨(R u23 Z1163 23),(R u107 Z2233 107),Z4202,(R Z6058 u70 70)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6966 u70 70),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1471,Z2574,(R Z5015 u96 96)⟩,⟨⟨(R u107 Z558 107),(R Z7458 u94 94),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1779,(R u49 Z2902 49),(R Z5212 u96 96)⟩,⟨(R Z984 u87 87),(R Z2021 u167 167),Z3560,Z5599⟩,⟨Z1286,(R u107 Z2272 107),(R Z4432 u96 96),(R Z6410 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6724 u68 68) u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1335,(R u45 Z2333 45),(R Z4558 u96 96)⟩,⟨⟨(R u65 Z437 65),(R (R Z7073 u71 71) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1544 u62 62),(R u60 Z2648 60),(R (R Z5083 u78 78) u112 112)⟩,⟨⟨(R (R Z692 u16 16) u142 142),(R Z7601 u94 94),(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,Z1856,(R u127 (R u107 Z3042 107) 127),Z5262⟩,⟨Z1077,(R u109 (R u107 Z2140 107) 109),Z3854,(R Z5693 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z6852 u68 68) u94 94),Z35,Z35⟩,(R (R Z1383 u28 28) u155 155),(R u113 Z2511 113),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z488,(R Z7218 u94 94),Z488,Z488⟩,(R u127 Z1617 127),(R Z2731 u125 125),(R Z5132 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7737 u28 28) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z1925 109),(R u128 (R u127 Z3246 127) 128),Z5367⟩,⟨Z1115,(R u43 Z2216 43),(R Z4142 u78 78),(R (R Z5763 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6937 u70 70) u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1441,(R u49 Z2531 49),Z4991⟩,⟨⟨(R u43 Z525 43),Z7420,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1755,(R u127 Z2830 127),(R (R Z5160 u78 78) u112 112)⟩,⟨⟨Z931,(R Z7788 u94 94),Z931,Z931⟩,Z1975,Z3412,Z5458⟩,⟨(R u23 Z1167 23),(R u107 Z2240 107),Z4210,(R (R Z6078 u70 70) u104 104)⟩⟩,⟨⟨⟨Z264,(R (R Z6993 u28 28) u70 70),Z264,Z264⟩,(R (R Z1514 u94 94) u125 125),(R u49 Z2588 49),(R Z5058 u78 78)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z7479,(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,Z1784,Z2946,(R Z5237 u96 96)⟩,⟨Z992,(R (R (R Z2046 u71 71) u104 104) u111 111),Z3633,(R Z5608 u96 96)⟩,⟨Z1301,(R u45 Z2301 45),Z4472,Z6430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6784 u68 68) u94 94),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1342,(R u109 Z2360 109),(R Z4563 u96 96)⟩,⟨⟨Z455,(R (R Z7098 u71 71) u94 94),Z455,Z455⟩,(R u23 Z1574 23),(R (R Z2676 u120 120) u124 124),(R (R Z5092 u78 78) u96 96)⟩,⟨⟨(R (R Z697 u16 16) u142 142),Z7608,(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,Z1866,(R (R (R u60 Z3073 60) u64 64) u188 188),(R Z5270 u96 96)⟩,⟨Z1093,(R Z2176 u170 170),Z4080,(R Z5711 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6869 u68 68) u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1388,(R u113 Z2515 113),Z4940⟩,⟨⟨Z500,(R Z7255 u28 28),Z500,Z500⟩,(R (R (R (R Z1649 u16 16) u24 24) u64 64) u160 160),(R u56 Z2750 56),(R Z5140 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7754 u28 28) u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1939,Z3322,(R Z5375 u96 96)⟩,⟨(R u88 Z1125 88),(R u43 Z2223 43),(R (R Z4150 u78 78) u96 96),Z5790⟩⟩,⟨⟨⟨Z151,(R Z6941 u70 70),Z151,Z151⟩,(R Z1460 u96 96),(R u113 Z2551 113),(R Z4997 u112 112)⟩,⟨⟨(R u107 Z542 107),(R (R Z7444 u28 28) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1770,(R u56 Z2846 56),(R (R Z5173 u78 78) u112 112)⟩,⟨⟨(R u23 Z941 23),(R Z7819 u104 104),(R u23 Z941 23),(R u23 Z941 23)⟩,(R (R Z1993 u70 70) u104 104),Z3488,(R Z5466 u96 96)⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R u43 Z2246 43),Z4220,Z6182⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z7004 u70 70) u94 94),(R Z269 u8 8),(R Z269 u8 8)⟩,(R Z1518 u125 125),(R u113 Z2605 113),(R (R Z5063 u78 78) u96 96)⟩,⟨⟨(R u80 Z604 80),(R (R Z7525 u28 28) u104 104),(R u80 Z604 80),(R u80 Z604 80)⟩,(R u43 Z1802 43),(R u60 Z2962 60),(R Z5242 u112 112)⟩,⟨(R u88 Z1016 88),Z2051,Z3641,(R (R Z5612 u96 96) u112 112)⟩,⟨Z1306,(R u45 Z2311 45),(R Z4494 u112 112),(R Z6498 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6809 u68 68) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1349,(R u45 (R u43 Z2393 43) 45),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z472,(R (R Z7141 u71 71) u94 94),Z472,Z472⟩,(R u23 Z1580 23),(R u49 Z2688 49),(R Z5116 u78 78)⟩,⟨⟨(R (R Z748 u16 16) u143 143),(R Z7620 u104 104),(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,(R Z1887 u68 68),(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),Z5340⟩,⟨Z1101,Z2201,(R Z4084 u96 96),(R Z5733 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6886 u70 70) u71 71),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1393,(R u113 Z2521 113),Z4953⟩,⟨⟨(R Z507 u78 78),(R Z7402 u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u113 (R u65 Z1714 65) 113),(R u126 Z2777 126),(R (R Z5148 u78 78) u96 96)⟩,⟨⟨Z906,(R Z7772 u94 94),Z906,Z906⟩,Z1956,Z3352,Z5432⟩,⟨(R u23 Z1159 23),(R u107 Z2228 107),(R Z4158 u78 78),(R (R Z6006 u68 68) u104 104)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z6961 u28 28) u70 70),(R Z167 u8 8),(R Z167 u8 8)⟩,(R (R Z1465 u96 96) u124 124),(R u113 Z2555 113),(R Z5007 u112 112)⟩,⟨⟨(R u107 Z551 107),(R Z7454 u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1774,(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184),(R Z5198 u96 96)⟩,⟨Z971,Z2008,Z3498,Z5589⟩,⟨Z1279,(R u60 (R u43 Z2250 43) 60),Z4328,(R Z6314 u94 94)⟩⟩,⟨⟨⟨Z315,(R Z7012 u70 70),Z315,Z315⟩,Z1524,(R u113 Z2617 113),(R Z5067 u78 78)⟩,⟨⟨(R u45 Z634 45),(R Z7554 u104 104),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u107 Z1827 107),(R u126 Z2989 126),Z5250⟩,⟨(R u88 Z1022 88),(R u56 Z2057 56),Z3773,Z5655⟩,⟨Z1314,(R u109 Z2317 109),Z4520,(R Z6554 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6638,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1325,Z2329,(R Z4554 u96 96)⟩,⟨⟨(R Z322 u8 8),(R (R Z7025 u70 70) u104 104),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1533,(R u60 (R u56 Z2645 56) 60),(R (R Z5078 u78 78) u96 96)⟩,⟨⟨(R u109 Z664 109),(R Z7598 u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1849,(R u60 (R u43 Z3009 43) 60),Z5259⟩,⟨Z1042,(R u45 (R u43 Z2103 43) 45),Z3842,(R Z5666 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6849 u68 68) u94 94),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1358 u94 94),(R u113 Z2508 113),Z4652⟩,⟨⟨Z481,(R Z7192 u28 28),Z481,Z481⟩,Z1610,(R u113 Z2719 113),(R (R Z5128 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7701 u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z1899 45),(R u128 (R u126 Z3198 126) 128),Z5357⟩,⟨Z1112,Z2206,(R Z4124 u78 78),(R (R Z5756 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z6911 u70 70) u104 104),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,Z1410,(R u49 Z2528 49),Z4980⟩,⟨⟨(R u43 Z519 43),(R Z7417 u104 104),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1746,(R u56 (R u23 Z2794 23) 56),(R Z5157 u78 78)⟩,⟨⟨Z926,(R (R Z7783 u94 94) u104 104),Z926,Z926⟩,(R Z1966 u166 166),Z3375,Z5448⟩,⟨(R u23 Z1164 23),(R u107 Z2234 107),Z4204,(R (R Z6062 u28 28) u70 70)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6967 u70 70),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1503,Z2575,(R (R Z5016 u96 96) u112 112)⟩,⟨⟨Z559,(R Z7459 u94 94),Z559,Z559⟩,Z1780,(R u113 Z2928 113),Z5216⟩,⟨(R Z985 u87 87),Z2034,Z3601,Z5600⟩,⟨Z1287,(R u107 Z2277 107),Z4444,(R Z6414 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6725 u68 68) u70 70) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1336,(R u45 Z2334 45),(R Z4560 u96 96)⟩,⟨⟨(R u65 Z440 65),(R Z7078 u71 71),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1545 u62 62),Z2664,(R Z5089 u78 78)⟩,⟨⟨(R (R Z693 u16 16) u142 142),(R Z7602 u94 94),(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,(R Z1858 u164 164),(R u127 (R u107 Z3044 107) 127),(R Z5263 u112 112)⟩,⟨(R Z1089 u87 87),(R u109 (R u107 Z2141 107) 109),Z3866,(R Z5708 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6857 u68 68) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1384 u28 28) u155 155),(R u113 Z2512 113),(R Z4913 u78 78)⟩,⟨⟨Z489,(R Z7239 u94 94),Z489,Z489⟩,(R (R Z1619 u87 87) u96 96),Z2734,(R (R Z5133 u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7738 u28 28) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z1930 109),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z5368 u112 112)⟩,⟨(R (R Z1117 u24 24) u150 150),(R u43 Z2218 43),(R Z4144 u78 78),(R Z5768 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6938 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1442,(R u49 Z2532 49),(R Z4992 u96 96)⟩,⟨⟨(R u43 Z530 43),(R Z7434 u28 28),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1756,(R (R Z2836 u87 87) u120 120),(R Z5165 u78 78)⟩,⟨⟨Z932,(R Z7791 u94 94),Z932,Z932⟩,Z1986,Z3415,(R Z5459 u112 112)⟩,⟨(R u23 Z1168 23),(R (R u107 Z2241 107) u111 111),Z4212,(R Z6086 u70 70)⟩⟩,⟨⟨⟨Z265,(R (R Z7001 u70 70) u94 94),Z265,Z265⟩,(R (R Z1515 u94 94) u125 125),(R u113 Z2602 113),(R Z5060 u78 78)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z7483,(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,(R u43 Z1789 43),(R u60 Z2949 60),Z5238⟩,⟨Z993,(R (R (R Z2047 u71 71) u104 104) u111 111),Z3635,(R Z5609 u96 96)⟩,⟨Z1302,(R u45 Z2307 45),(R Z4474 u96 96),Z6434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6786 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1343,(R u126 (R u109 Z2361 109) 126),(R Z4564 u96 96)⟩,⟨⟨Z459,(R (R Z7101 u71 71) u104 104),Z459,Z459⟩,Z1575,(R (R Z2679 u120 120) u124 124),(R Z5093 u78 78)⟩,⟨⟨Z724,(R Z7612 u104 104),Z724,Z724⟩,Z1877,(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),(R Z5271 u96 96)⟩,⟨(R Z1094 u87 87),(R Z2177 u170 170),(R Z4081 u96 96),(R (R Z5712 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6870 u68 68) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1389,(R u113 Z2516 113),Z4941⟩,⟨⟨Z501,(R Z7261 u94 94),Z501,Z501⟩,(R (R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64) u160 160),(R Z2759 u62 62),(R Z5141 u78 78)⟩,⟨⟨Z883,(R (R Z7755 u28 28) u104 104),Z883,Z883⟩,Z1943,Z3325,(R Z5376 u96 96)⟩,⟨Z1128,(R u43 Z2224 43),(R (R Z4152 u78 78) u96 96),(R Z5978 u68 68)⟩⟩,⟨⟨⟨Z161,(R Z6942 u70 70),Z161,Z161⟩,(R (R Z1461 u96 96) u124 124),(R u113 Z2552 113),(R Z5002 u96 96)⟩,⟨⟨(R u107 Z545 107),(R Z7449 u28 28),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1771,(R u56 Z2852 56),Z5195⟩,⟨⟨(R u23 Z953 23),(R Z7833 u104 104),(R u23 Z953 23),(R u23 Z953 23)⟩,(R Z1994 u70 70),Z3491,(R Z5467 u96 96)⟩,⟨Z1254,(R u43 Z2247 43),Z4228,(R Z6198 u94 94)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z7005 u70 70) u94 94),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1520,(R u113 Z2613 113),(R Z5064 u78 78)⟩,⟨⟨(R Z615 u68 68),(R Z7531 u94 94),(R Z615 u68 68),(R Z615 u68 68)⟩,(R u107 Z1815 107),(R Z2971 u62 62),Z5247⟩,⟨Z1017,(R u56 Z2052 56),Z3756,Z5632⟩,⟨Z1307,(R (R u45 Z2312 45) u173 173),(R Z4496 u112 112),(R (R Z6534 u28 28) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6811 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1353,(R u45 (R u43 Z2395 43) 45),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨Z475,(R (R Z7158 u71 71) u104 104),Z475,Z475⟩,(R u23 Z1583 23),(R u49 Z2694 49),(R (R Z5117 u78 78) u96 96)⟩,⟨⟨(R u80 Z753 80),Z7623,(R u80 Z753 80),(R u80 Z753 80)⟩,(R (R Z1888 u68 68) u104 104),(R u45 Z3124 45),Z5341⟩,⟨Z1102,Z2202,Z4096,(R Z5738 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6888 u70 70) u71 71),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1394,Z2522,Z4954⟩,⟨⟨(R Z508 u78 78),(R Z7405 u104 104),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u113 (R u65 Z1720 65) 113),(R u126 Z2778 126),(R (R Z5149 u78 78) u96 96)⟩,⟨⟨Z907,(R (R Z7776 u94 94) u104 104),Z907,Z907⟩,Z1959,Z3357,(R Z5433 u96 96)⟩,⟨(R u23 Z1160 23),(R u107 Z2229 107),(R Z4164 u78 78),(R Z6034 u70 70)⟩⟩,⟨⟨⟨Z194,(R (R Z6962 u70 70) u94 94),Z194,Z194⟩,Z1466,(R u113 Z2556 113),(R Z5012 u96 96)⟩,⟨⟨(R u107 Z554 107),(R (R Z7455 u94 94) u104 104),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1775,(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184),Z5209⟩,⟨Z972,(R Z2017 u167 167),Z3517,Z5590⟩,⟨Z1281,(R u43 Z2251 43),(R Z4329 u96 96),(R Z6326 u104 104)⟩⟩,⟨⟨⟨(R u23 Z316 23),(R (R Z7016 u70 70) u104 104),(R u23 Z316 23),(R u23 Z316 23)⟩,Z1525,Z2626,(R (R Z5068 u78 78) u112 112)⟩,⟨⟨(R u109 Z657 109),(R (R Z7588 u28 28) u94 94),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u107 Z1828 107),(R u126 Z2990 126),Z5251⟩,⟨(R u88 Z1026 88),Z2060,Z3810,(R Z5658 u112 112)⟩,⟨Z1315,(R u109 Z2322 109),Z4528,(R Z6574 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6658 u104 104),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1326,(R u45 Z2330 45),(R Z4555 u96 96)⟩,⟨⟨Z406,(R Z7027 u70 70),Z406,Z406⟩,Z1536,(R u60 (R u56 Z2646 56) 60),(R Z5080 u78 78)⟩,⟨⟨(R Z665 u78 78),(R (R Z7599 u94 94) u104 104),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1850,(R u127 (R u107 Z3037 107) 127),Z5260⟩,⟨(R u23 Z1044 23),(R u109 (R u107 Z2129 107) 109),Z3847,(R (R Z5667 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z6850 u68 68) u94 94) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1359 u94 94),(R u113 Z2509 113),(R Z4656 u112 112)⟩,⟨⟨Z483,(R Z7193 u94 94),Z483,Z483⟩,(R u127 Z1611 127),(R u113 Z2720 113),(R Z5129 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7703 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z1918 109),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z5363 u96 96)⟩,⟨Z1113,(R u43 Z2213 43),(R Z4126 u78 78),(R Z5761 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6933 u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1411,(R u49 Z2529 49),(R Z4981 u96 96)⟩,⟨⟨(R u43 Z521 43),Z7418,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1748,(R u56 (R u23 Z2797 23) 56),(R Z5158 u78 78)⟩,⟨⟨Z927,(R (R Z7784 u94 94) u104 104),Z927,Z927⟩,(R Z1967 u166 166),Z3378,(R Z5449 u112 112)⟩,⟨(R u23 Z1165 23),(R u107 Z2238 107),Z4206,(R (R Z6066 u70 70) u94 94)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z6968 u70 70),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,Z1504,(R u49 Z2578 49),(R Z5042 u112 112)⟩,⟨⟨Z565,(R Z7474 u104 104),Z565,Z565⟩,Z1781,(R u113 Z2934 113),Z5235⟩,⟨(R Z988 u87 87),(R (R Z2043 u104 104) u111 111),Z3603,Z5601⟩,⟨Z1292,(R (R Z2294 u112 112) u124 124),(R Z4452 u112 112),Z6422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6742 u68 68) u71 71) u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1337,(R u45 Z2336 45),(R Z4561 u96 96)⟩,⟨⟨(R u65 Z446 65),(R (R Z7086 u71 71) u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1572,Z2670,(R Z5090 u78 78)⟩,⟨⟨(R (R Z694 u16 16) u142 142),(R Z7603 u94 94),(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,(R Z1862 u164 164),(R u107 Z3045 107),(R Z5268 u96 96)⟩,⟨(R Z1090 u87 87),Z2155,Z3868,(R Z5709 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6863 u68 68) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1385 u28 28) u155 155),(R u113 Z2513 113),(R Z4915 u78 78)⟩,⟨⟨Z495,Z7246,Z495,Z495⟩,(R (R (R (R Z1647 u24 24) u28 28) u64 64) u160 160),(R u56 Z2737 56),(R (R Z5138 u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7739 u28 28) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z1931 109),Z3317,(R Z5373 u96 96)⟩,⟨(R (R Z1119 u24 24) u150 150),(R u43 Z2219 43),(R Z4146 u78 78),(R (R Z5769 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6939 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1447,(R u113 Z2549 113),Z4994⟩,⟨⟨(R u43 Z531 43),(R Z7435 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1768,(R u56 Z2841 56),(R Z5166 u78 78)⟩,⟨⟨Z933,(R Z7792 u94 94),Z933,Z933⟩,(R (R Z1991 u70 70) u104 104),Z3417,(R Z5464 u96 96)⟩,⟨(R (R (R u23 Z1171 23) u24 24) u151 151),(R u43 Z2243 43),(R Z4214 u96 96),(R Z6094 u70 70)⟩⟩,⟨⟨⟨Z267,(R (R Z7002 u70 70) u94 94),Z267,Z267⟩,(R (R Z1516 u94 94) u125 125),(R u113 Z2603 113),(R Z5061 u78 78)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u140 140),(R Z7492 u94 94),(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,(R u43 Z1792 43),(R u60 Z2950 60),Z5239⟩,⟨Z999,(R (R Z2048 u71 71) u111 111),Z3637,(R Z5610 u96 96)⟩,⟨Z1304,(R u45 Z2309 45),(R Z4476 u96 96),Z6442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6787 u68 68) u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1347,(R u126 (R u109 Z2363 109) 126),(R Z4566 u96 96)⟩,⟨⟨Z466,(R (R Z7137 u71 71) u94 94),Z466,Z466⟩,(R u23 Z1577 23),(R (R Z2680 u120 120) u124 124),(R (R Z5097 u78 78) u112 112)⟩,⟨⟨(R (R Z746 u16 16) u143 143),(R Z7618 u104 104),(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,(R (R Z1885 u68 68) u104 104),(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),(R (R Z5272 u96 96) u112 112)⟩,⟨Z1095,(R Z2178 u170 170),(R Z4082 u96 96),Z5726⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6871 u68 68) u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1390,(R u113 Z2517 113),(R Z4942 u96 96)⟩,⟨⟨Z505,(R Z7263 u94 94),Z505,Z505⟩,(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64) u160 160),(R u126 Z2768 126),(R Z5142 u78 78)⟩,⟨⟨Z904,(R Z7764 u28 28),Z904,Z904⟩,Z1950,Z3326,(R (R Z5377 u96 96) u112 112)⟩,⟨(R u88 Z1134 88),(R (R u43 Z2225 43) u171 171),(R Z4154 u78 78),(R (R Z5990 u28 28) u68 68)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6943 u70 70),(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R Z1462 u96 96) u124 124),(R u113 Z2553 113),Z5005⟩,⟨⟨(R u107 Z547 107),(R Z7451 u28 28),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1772,(R (R (R u56 Z2861 56) u64 64) u184 184),Z5196⟩,⟨⟨Z960,(R Z7834 u104 104),Z960,Z960⟩,(R (R Z1995 u70 70) u104 104),Z3493,(R (R Z5468 u96 96) u112 112)⟩,⟨Z1255,(R u60 (R u43 Z2248 43) 60),(R Z4274 u96 96),Z6226⟩⟩,⟨⟨⟨Z272,(R (R Z7006 u70 70) u94 94),Z272,Z272⟩,Z1521,(R u113 Z2614 113),(R Z5065 u78 78)⟩,⟨⟨(R u45 Z622 45),(R Z7535 u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u107 Z1818 107),(R u126 Z2978 126),(R Z5248 u96 96)⟩,⟨Z1019,Z2054,Z3765,(R Z5638 u112 112)⟩,⟨Z1312,(R u109 Z2314 109),(R Z4514 u96 96),(R Z6542 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6812 u68 68) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1354 u94 94),(R u49 Z2505 49),Z4592⟩,⟨⟨Z477,(R (R Z7160 u71 71) u104 104),Z477,Z477⟩,Z1584,(R u113 Z2708 113),(R Z5118 u78 78)⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R (R Z7688 u28 28) u94 94),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,(R (R Z1889 u68 68) u104 104),(R u45 Z3125 45),(R Z5342 u96 96)⟩,⟨Z1103,Z2203,(R Z4102 u112 112),(R Z5753 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6892 u70 70) u71 71) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1395,(R u49 Z2524 49),Z4955⟩,⟨⟨(R Z510 u78 78),(R Z7413 u28 28),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u113 (R u65 Z1723 65) 113),(R u126 Z2780 126),(R (R Z5150 u78 78) u96 96)⟩,⟨⟨Z908,(R Z7777 u94 94),Z908,Z908⟩,Z1962,Z3359,Z5437⟩,⟨(R u23 Z1161 23),(R u107 Z2230 107),(R (R Z4170 u78 78) u112 112),(R Z6042 u70 70)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6963 u70 70),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1467,(R u113 Z2557 113),(R Z5013 u96 96)⟩,⟨⟨(R u107 Z556 107),(R Z7456 u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1777,(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184),Z5210⟩,⟨Z982,(R Z2018 u167 167),Z3521,(R Z5593 u112 112)⟩,⟨Z1283,(R u60 (R u43 Z2252 43) 60),(R Z4331 u96 96),Z6350⟩⟩,⟨⟨⟨(R u23 Z317 23),(R (R Z7022 u70 70) u104 104),(R u23 Z317 23),(R u23 Z317 23)⟩,Z1527,Z2628,(R Z5075 u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z7589 u28 28),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1830 107),(R u126 Z2991 126),Z5252⟩,⟨(R u88 Z1028 88),(R u56 Z2061 56),Z3813,(R Z5663 u96 96)⟩,⟨Z1316,(R u109 Z2324 109),Z4532,(R Z6586 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16269 ok16269)
